;;;; tracked.lisp — captures for a match with several threads alive: the
;;;; Pike VM's steps, made once and kept.
;;;;
;;;; WHY. A pinned match that wants its groups goes to the one-pass engine
;;;; (onepass.lisp) while one thread is alive at a character, and where two
;;;; are it went to the bounded backtracker (bounded.lisp). Two are alive
;;;; more often than a pattern's look suggests: XPath's \w takes symbols,
;;;; `=` among them, so (\w+)=(\d+) is ambiguous at every `=`; and (.+)/
;;;; is at every `/`. The backtracker walks such a match a state at a time,
;;;; about 45 ns a character: the groups of key12=36 cost 500 ns where
;;;; those of a date, one-pass, cost 50, and a scan of 4,000 such pairs took
;;;; 2.26 ms where Rust's regex and ICU took 0.5 (2026-10-10).
;;;;
;;;; WHAT. The Pike VM answers these already, in time linear in the match:
;;;; a list of threads in priority order, a row of captures to each, and at
;;;; each character a new list made by walking the closures of the threads
;;;; that take it. What it does at a character depends only on which NFA
;;;; states are on the list and on the character's class, not on what the
;;;; rows hold. So that work is done once for each (list, class) and kept:
;;;;
;;;;  - a STATE is a thread list, the NFA states of its entries in priority
;;;;    order up to and with its first :accept (the Pike VM drops what
;;;;    comes after an accept, so no more is kept);
;;;;  - a TRANSITION, per class of the next character and per whether that
;;;;    character is the input's last, is the next state and a MAP: for
;;;;    each cell of each of the next list's rows, the cell of the current
;;;;    rows it is a copy of, or -1 for the position.
;;;;
;;;; A step, once made, is one load and the map's MOVES, made one after
;;;; another in the rows themselves: a cell that copies itself is left
;;;; alone, and the rest are ordered so that none is written before a later
;;;; move has read it (%TRACKED-MOVES). Copying every cell from one set of
;;;; rows to another, as the first cut did, was twelve to eighteen cells a
;;;; character and most of the pass's time.
;;;;
;;;; The closure is the Pike VM's own (%ADD-THREAD-FN), walked from rows of
;;;; markers, as onepass.lisp walks its one thread's: afterwards each cell
;;;; of each emitted row holds a position (written here), or the marker of
;;;; the cell it came from. So the priority order, the dedup of states and
;;;; the empty-iteration rule are that function's, not copies of them.
;;;;
;;;; WHY IT IS THE PIKE VM'S ANSWER. A thread list after a character is a
;;;; function of the list before and the character (%STEP-THREADS), and each
;;;; row on it is a row from before with the closure's writes made; the map
;;;; records exactly those. An :accept on the list is the match in hand, a
;;;; later one replacing an earlier (a pinned run's threads all start
;;;; together). With LIMIT, the end the search DFAs already found, only the
;;;; accept at LIMIT is read: the Pike VM's last accept is that one.
;;;;
;;;; A RUN OF ONE TRANSITION. In a loop's run (the \w+ of key12, the .+ of
;;;; a path) the same transition leads from a state to itself, character
;;;; after character, and most of its cells copy themselves. A cell whose
;;;; chain of sources ends at a cell that copies itself stops changing
;;;; after as many steps as the chain is long; the others, whose chain
;;;; reaches the position or goes round, are its VOLATILE cells. Once the
;;;; transition has been taken DEPTH times running (DEPTH the longest such
;;;; chain) the settled cells hold what they will go on holding, and a step
;;;; makes only the volatile cells' moves: one or two, where the map has a
;;;; dozen.
;;;;
;;;; SCOPE. A pinned run (an anchored pattern, or the capture pass after
;;;; the search DFAs) with captures wanted, of a warm regex (its states are
;;;; keyed by the alphabet's classes), with no context assert and no tags.
;;;; One-pass is still tried first, and is three times as fast where it
;;;; serves. A capture zone's groups are the backtracker's by promise
;;;; (%EXACT-GROUPS) and never come here. A regex whose lists pass
;;;; +TRACKED-MAX-STATES+ stops using this for good.
;;;;
;;;; THREADS. The table and the state vectors are shared and only ever
;;;; added to; a transition is built whole and then published into its
;;;; slot (%PUBLISH), and two threads that build the same one publish
;;;; equals. The rows are the borrowed simulation's, one run's at a time.

(in-package #:heddle)

(defvar *tracked-enabled* t
  "When true, a pinned :thompson match that wants its groups and is not
   one-pass reads them by the cached thread lists of tracked.lisp, not by
   the bounded backtracker. NIL leaves it to the backtracker and the Pike
   VM, as before; the answers are the same.")

(defconstant +tracked-max-states+ 1024
  "Thread lists a regex may keep (tracked.lisp). One that would pass this
   stops using them: the bounded backtracker reads its groups from then.")

(defstruct (tracked-table (:conc-name tkb-))
  ;; thread list (a list of NFA ids) -> its state vector
  (states (make-hash-table :test 'equal :synchronized t))
  ;; the transition a run begins with, by (at the start, at the end)
  (initial (make-array 4 :initial-element nil))
  ;; cells a row has past the program's own: 1 in a table of seeded lists
  ;; (TRACKED-SEARCH), where each thread carries where it began
  (extra 0 :type fixnum))

(defstruct (tracked-state (:conc-name tks-))
  ;; the list's NFA states in priority order; the consuming ones first,
  ;; then its :accept if it has one
  (ids #() :type (simple-array fixnum (*)))
  (tests #() :type simple-vector))

;;; A state as the run walks it, a simple vector V over NC classes:
;;;   [2K], [2K+1]   class K's transition, the next character not the last
;;;                  and the last: a transition, :DEAD, or NIL until made
;;;   [2NC]          how many of the list's entries consume (they come first)
;;;   [2NC+1]        whether an :accept follows them
;;;   [2NC+2]        the TRACKED-STATE
;;; A transition is a simple vector too:
;;;   [0] the next state's V   [1] its moves   [2] its volatile cells'
;;;   moves, or NIL   [3] its depth (see A RUN OF ONE TRANSITION, above)
;;; and what a run begins with (%TRACKED-INITIAL) the first state's V and a
;;; map, since its rows are written, not moved.

(defun %tracked-table (compiled)
  (or (compiled-thompson-regex-tracked compiled)
      (let ((fresh (make-tracked-table)))
        (or (sb-ext:compare-and-swap (compiled-thompson-regex-tracked compiled) nil fresh)
            fresh))))

(defun %tracked-intern (table program alphabet ids &optional seeding)
  "The state vector of the thread list IDS, made on first sight. SEEDING, in
   a table of seeded lists: no match has been seen on the way here, so a
   thread from the program's start joins the list at every step; the same
   list after a match is another state."
  (let ((states (tkb-states table))
        (key (if seeding (cons -1 ids) ids)))
    (sb-ext:with-locked-hash-table (states)
      (or (gethash key states)
          (let* ((nc (alpha-count alphabet))
                 (accept (and ids (eq (svref (tp-kinds program) (car (last ids))) :accept) t))
                 (m (- (length ids) (if accept 1 0)))
                 (v (make-array (+ (* 2 nc) 4) :initial-element nil)))
            (setf (svref v (* 2 nc)) m
                  (svref v (+ (* 2 nc) 1)) accept
                  (svref v (+ (* 2 nc) 2))
                  (make-tracked-state
                   :ids (coerce ids '(simple-array fixnum (*)))
                   :tests (coerce (loop for id in ids repeat m collect (svref (tp-tests program) id))
                                  'simple-vector))
                  (svref v (+ (* 2 nc) 3)) (and seeding t))
            (setf (gethash key states) v))))))

(defun %tracked-loop-cells (map)
  "(values volatile depth) of MAP as a transition from a state to itself:
   the cells that go on changing when it is taken again and again, and the
   longest chain of sources among the cells that settle."
  (declare (type (simple-array fixnum (*)) map))
  (let ((n (length map)) (volatile '()) (depth 0))
    (dotimes (x n)
      (let ((y x) (steps 0))
        (loop
          (let ((source (aref map y)))
            (cond ((minusp source) (push x volatile) (return))
                  ;; a cell outside the lists' rows, which holds what it holds
                  ((>= source n) (setf depth (max depth (1+ steps))) (return))
                  ((= source y) (setf depth (max depth steps)) (return))
                  ;; round a ring of cells that copy one another
                  ((> steps n) (push x volatile) (return))
                  (t (setf y source) (incf steps)))))))
    (values (coerce (nreverse volatile) '(simple-array fixnum (*))) depth)))

(declaim (inline %tracked-temp %tracked-unset))

(defun %tracked-temp (program w)
  "The index of the rows' spare cell: past a row of W cells for every NFA
   state of PROGRAM."
  (declare (type fixnum w))
  (* (max 1 (tp-n program)) w))

(defun %tracked-unset (program w)
  "The index of the rows' unset cell, after the spare one: it holds -1 and
   is never written, for a move to copy into a cell of a thread that begins
   with nothing captured."
  (declare (type fixnum w))
  (1+ (%tracked-temp program w)))

(defun %tracked-moves (map cells temp)
  "MAP's writes to CELLS, a list of cells, as moves to make ONE AFTER
   ANOTHER in the rows themselves: a fixnum vector of (cell source) pairs,
   source -1 for the position. A map says what every cell becomes from the
   rows as they were, all at once; made in place, a write must not land on
   a cell that a later move still has to read. So a move is put down only
   when no move still to come reads its cell. Where every one left is read
   by another (they copy round a ring), one cell's value is first saved in
   the spare cell TEMP and its readers pointed there. One spare is enough:
   the move that reads it is put down before the next ring is opened,
   since opening a ring frees a move and freed moves go first."
  (declare (type (simple-array fixnum (*)) map) (type fixnum temp))
  (let ((pending (loop for x in cells collect (cons x (aref map x))))
        (moves '()))
    (loop while pending
          do (let ((free (find-if (lambda (move)
                                    (notany (lambda (other) (= (cdr other) (car move))) pending))
                                  pending)))
               (if free
                   (progn (push (car free) moves) (push (cdr free) moves)
                          (setf pending (remove free pending)))
                   (let ((cell (car (first pending))))
                     (push temp moves) (push cell moves)
                     (dolist (other pending)
                       (when (= (cdr other) cell) (setf (cdr other) temp)))))))
    (coerce (nreverse moves) '(simple-array fixnum (*)))))

(defun %tracked-collect (table program alphabet sim count w live &optional origin seeding)
  "(values next map) for the closure just walked: its COUNT entries are in
   SIM's DENSE-A and their rows, of markers, in its CAPS-A. NEXT is the
   state vector of the list they make, up to and with the first :accept,
   and MAP, per cell of that list's rows, the cell it copies or -1 for the
   position. NIL when the closure emitted nothing.

   A marker names a cell of one of the LIVE threads the closure was walked
   from; one past them is a thread from the program's start, whose cells
   were unset, and its copies are of the rows' unset cell (%TRACKED-UNSET).
   In a table of seeded lists a row has a cell more, where its thread
   began: ORIGIN says, per entry, the thread it was walked from, or -1 for
   one that begins here. SEEDING: the list walked from was seeded, and
   NEXT is too unless it holds an :accept."
  (declare (type fixnum count w live))
  (let* ((dense (ts-dense-a sim)) (caps (ts-caps-a sim))
         (accept (position-if (lambda (id) (eq (svref (tp-kinds program) id) :accept)) dense :end count))
         (n (if accept (1+ accept) count))
         (extra (tkb-extra table))
         (rw (+ w extra))
         (unset (%tracked-unset program rw)))
    (declare (type fixnum n extra rw unset))
    (unless (zerop n)
      (let ((map (make-array (* n rw) :element-type 'fixnum)))
        (dotimes (j n)
          ;; a cell the closure wrote holds the position, which is not
          ;; negative; any other holds the marker of the cell it copies
          (dotimes (c w)
            (let ((value (aref caps (+ (* j w) c))))
              (setf (aref map (+ (* j rw) c))
                    (if (>= value 0)
                        -1
                        (multiple-value-bind (i cell) (floor (- -2 value) w)
                          (if (< i live) (+ (* i rw) cell) unset))))))
          (when (plusp extra)
            (let ((from (aref (the (simple-array fixnum (*)) origin) j)))
              (setf (aref map (+ (* j rw) w))
                    (if (minusp from) -1 (+ (* from rw) w))))))
        (values (%tracked-intern table program alphabet (coerce (subseq dense 0 n) 'list)
                                 (and seeding (null accept)))
                map)))))

(defun %tracked-compute (table program alphabet sim v ch at-end w)
  "The transition of the state vector V on CH (and on every character of
   its class), the character the input's last or not: the Pike VM's step,
   each thread that takes CH walked from a row of its own markers. Cell C
   of thread I is marked -2 - (I W + C). :DEAD when no thread takes it.

   A seeded list (TRACKED-SEARCH) then has the program's start walked too,
   at the position after CH and after every thread, as the Pike VM seeds a
   search: its row's markers are those of a thread past the list's last,
   which %TRACKED-COLLECT reads as unset."
  (declare (type simple-vector v) (type character ch) (type fixnum w))
  (let* ((nc (alpha-count alphabet))
         (state (svref v (+ (* 2 nc) 2)))
         (m (svref v (* 2 nc)))
         (seeding (svref v (+ (* 2 nc) 3)))
         (rw (+ w (tkb-extra table)))
         (row (ts-row sim)) (dense (ts-dense-a sim))
         ;; per entry emitted, the thread it was walked from
         (origin (make-array (max 1 (tp-n program)) :element-type 'fixnum :initial-element -1))
         (count 0))
    (declare (type fixnum m count rw) (type (simple-array fixnum (*)) row))
    (incf (ts-gen sim))
    (setf (ts-emit-caps sim) (ts-caps-a sim))
    (dotimes (i m)
      (when (funcall (the function (svref (tks-tests state) i)) ch)
        (dotimes (c w) (setf (aref row c) (- -2 (+ (* i w) c))))
        (setf (ts-carry sim) row)
        ;; the position after CH, on a stand-in input: the closure's
        ;; asserts read only whether that is the end (no context here)
        (let ((before count))
          (setf count (%add-thread-fn sim dense nil count
                                      (aref (tp-next1 program) (aref (tks-ids state) i))
                                      0 1 "  " (if at-end 1 2) nil 0))
          (loop for j from before below count do (setf (aref origin j) i)))))
    (when seeding
      (dotimes (c w) (setf (aref row c) (- -2 (+ (* m w) c))))
      (setf (ts-carry sim) row)
      (setf count (%add-thread-fn sim dense nil count (tp-start program)
                                  0 1 "  " (if at-end 1 2) nil 0)))
    (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
    (multiple-value-bind (next map) (%tracked-collect table program alphabet sim count w m origin seeding)
      (if (null next)
          :dead
          (let ((temp (%tracked-temp program rw)))
            ;; back to V itself: a loop's run, with its short step
            (multiple-value-bind (volatile depth)
                (if (eq next v) (%tracked-loop-cells map) (values nil 0))
              (vector next
                      ;; a cell that copies itself is left where it is
                      (%tracked-moves map (loop for x below (length map)
                                                unless (= (aref map x) x) collect x)
                                      temp)
                      (and volatile (%tracked-moves map (coerce volatile 'list) temp))
                      depth)))))))

(defun %tracked-initial (table program alphabet sim at-start at-end w)
  "What a run begins with, a vector of the first state's vector and a map,
   or :DEAD: the closure of the program's start, at a position that is (or
   is not) the start and the end. The map's cells are -1 where the closure
   wrote the position; any other cell is unset."
  (declare (type fixnum w))
  (let ((slot (+ (if at-start 2 0) (if at-end 1 0))))
    (or (svref (tkb-initial table) slot)
        (let* ((row (ts-row sim))
               (pos (if at-start 0 1))
               (len (if at-end pos (1+ pos))))
          (declare (type (simple-array fixnum (*)) row))
          (incf (ts-gen sim))
          (setf (ts-emit-caps sim) (ts-caps-a sim))
          (dotimes (c w) (setf (aref row c) (- -2 c)))
          (setf (ts-carry sim) row)
          (let ((count (%add-thread-fn sim (ts-dense-a sim) nil 0 (tp-start program)
                                       0 pos "  " len nil 0)))
            (setf (ts-carry sim) nil (ts-emit-caps sim) nil)
            ;; no thread to copy from: every cell not written is unset, and
            ;; in a table of seeded lists every entry begins here
            (multiple-value-bind (next map)
                (%tracked-collect table program alphabet sim count w 0
                                  (make-array (max 1 (tp-n program)) :element-type 'fixnum
                                                                     :initial-element -1)
                                  (plusp (tkb-extra table)))
              (let ((first (if next (vector next map) :dead)))
                (%publish (svref (tkb-initial table) slot) first)
                first)))))))

(defun %tracked-rows (sim program w)
  "SIM's rows for a run here: a row of W cells for every NFA state, which is
   as many as a thread list can hold, and after them the spare cell
   %TRACKED-MOVES uses (%TRACKED-TEMP) and the unset one (%TRACKED-UNSET).
   Made on first use: not every simulation's regex comes here."
  (declare (type fixnum w))
  (let ((cells (1+ (%tracked-unset program w))))
    (when (< (length (ts-tk-rows sim)) cells)
      (setf (ts-tk-rows sim) (make-array cells :element-type 'fixnum :initial-element -1)))
    (ts-tk-rows sim)))

(defun %tracked-eligible-p (compiled)
  "Whether a pinned run of COMPILED that wants its groups may be read here."
  (and *tracked-enabled*
       (not (compiled-thompson-regex-tracked-off compiled))
       ;; its states are keyed by the alphabet a warm regex has
       (compiled-thompson-regex-warm compiled)
       (let ((program (compiled-thompson-regex-program compiled)))
         (and (tp-capture-table program)
              (plusp (tp-row-width program))
              (not (tp-tags program))
              (not (tp-context-asserts program))
              (program-alphabet program)
              t))))

(defun tracked-run (compiled input start end limit)
  "THOMPSON-RUN's answer with groups for the match pinned at START, (values
   match-start match-end groups) or NIL NIL NIL, by the cached thread lists
   of this file. With LIMIT, the end the search already found, no character
   past it is read and the groups are those of the match that ends there.
   :FALLBACK when the regex's lists pass their budget, or no match ends at
   LIMIT (which would be a disagreement with the search, and is counted).
   Call it only when %TRACKED-ELIGIBLE-P."
  (declare (type simple-string input) (type fixnum start end) (optimize speed))
  (let* ((program (compiled-thompson-regex-program compiled))
         (alphabet (program-alphabet program))
         (w (tp-row-width program))
         (table (%tracked-table compiled))
         (sim (%borrow-sim compiled program))
         (rows (%tracked-rows sim program w))
         (best (ts-best sim))
         (best-end nil)
         (ascii (alpha-ascii alphabet))
         (n2 (* 2 (alpha-count alphabet)))
         (stop (if limit (min end (the fixnum limit)) end))
         (pos start)
         (first (%tracked-initial table program alphabet sim (zerop start) (= start end) w)))
    (declare (type alphabet alphabet) (type fixnum w n2 stop pos)
             (type (simple-array fixnum (*)) rows best ascii))
    (let ((outcome
            (if (eq first :dead)
                :done
                (%string-cases (input)
                  (let ((v (svref first 0))
                        ;; the transition last taken, and how many times
                        ;; running it has been
                        (last nil)
                        (reps 0))
                    ;; unchecked: a class is below NC and a state vector
                    ;; holds 2NC + 3; a move's cell and source are within
                    ;; the rows, which hold a row for every NFA state and
                    ;; the spare cell
                    (declare (type simple-vector v) (type fixnum reps)
                             (optimize speed (safety 0)))
                    ;; the first rows: the position where the closure wrote
                    ;; it, unset elsewhere
                    (let ((map (svref first 1)))
                      (declare (type (simple-array fixnum (*)) map))
                      (dotimes (x (length map))
                        (setf (aref rows x) (if (minusp (aref map x)) start -1))))
                    (loop
                      ;; an accept on the list: the match in hand, a later
                      ;; one replacing an earlier. With LIMIT only the one
                      ;; there is wanted, and the rows before it not copied.
                      (when (and (svref v (1+ n2)) (or (null limit) (= pos stop)))
                        (let ((from (* w (the fixnum (svref v n2)))))
                          (declare (type fixnum from))
                          (dotimes (c w) (setf (aref best c) (aref rows (+ from c)))))
                        (setf best-end pos))
                      (when (>= pos stop) (return :done))
                      (let* ((ch (schar input pos))
                             (code (char-code ch))
                             (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                             (slot (+ (* 2 k) (if (= (1+ pos) end) 1 0)))
                             (tr (or (svref v slot)
                                     ;; not made yet: the Pike VM's step,
                                     ;; kept for every later run
                                     (if (>= (hash-table-count (tkb-states table)) +tracked-max-states+)
                                         (progn (setf (compiled-thompson-regex-tracked-off compiled) t)
                                                (return :fallback))
                                         (let ((made (%tracked-compute table program alphabet sim v ch
                                                                       (= (1+ pos) end) w)))
                                           (%publish (svref v slot) made)
                                           made)))))
                        (declare (type fixnum k slot))
                        (when (eq tr :dead) (return :done))
                        (let ((again (eq tr last)))
                          ;; every cell that does not copy itself, or, in a
                          ;; run of this transition long enough for the
                          ;; others to have settled, only the volatile ones
                          (let ((moves (if (and again (svref tr 2) (>= reps (the fixnum (svref tr 3))))
                                           (svref tr 2)
                                           (svref tr 1)))
                                (at (1+ pos)))
                            (declare (type (simple-array fixnum (*)) moves) (type fixnum at))
                            (loop for i of-type fixnum from 0 below (length moves) by 2
                                  do (let ((source (aref moves (1+ i))))
                                       (setf (aref rows (aref moves i))
                                             (if (minusp source) at (aref rows source))))))
                          (if again
                              (incf reps)
                              (setf last tr reps 1)))
                        (setf v (svref tr 0))
                        (incf pos))))))))
      (multiple-value-prog1
          (cond ((eq outcome :fallback) :fallback)
                ((and limit (not (eql best-end limit)))
                 ;; the search DFAs ended a match at LIMIT and no thread
                 ;; accepts there: the two disagree. Counted, and the
                 ;; other engines asked.
                 (incf (compiled-thompson-regex-tracked-misses compiled))
                 :fallback)
                (best-end
                 (values start best-end
                         (%row-groups program (tp-capture-table program) best)))
                (t (values nil nil nil)))
        (%return-sim compiled sim)))))

(defvar *tracked-search-enabled* t
  "When true, a :thompson search that wants its groups, of a pattern whose
   groups the cached thread lists read (tracked.lisp), is made by those
   lists seeded at every position where its matches have come close
   together (TRACKED-SEARCH): one pass for the match and its groups. NIL
   leaves the match to the search DFAs and its groups to a pinned pass, as
   before; the answers are the same.")

(defun %tracked-search-note (compiled gap len)
  "Count a match found GAP characters into its search and LEN long, for
   %TRACKED-SEARCH-WANTED-P; the three sums are halved now and then, so
   that what the text is like now outweighs what it was."
  (declare (type fixnum gap len))
  (let ((seen (1+ (compiled-thompson-regex-search-seen compiled))))
    (incf (compiled-thompson-regex-search-gaps compiled) gap)
    (incf (compiled-thompson-regex-search-lens compiled) len)
    (if (< seen 256)
        (setf (compiled-thompson-regex-search-seen compiled) seen)
        (setf (compiled-thompson-regex-search-seen compiled) (ash seen -1)
              (compiled-thompson-regex-search-gaps compiled)
              (ash (compiled-thompson-regex-search-gaps compiled) -1)
              (compiled-thompson-regex-search-lens compiled)
              (ash (compiled-thompson-regex-search-lens compiled) -1)))))

(defun %tracked-search-usable-p (compiled)
  "Whether a search of COMPILED that wants its groups could be made by
   TRACKED-SEARCH at all: its groups are the cached lists' to read, and no
   cheaper reading serves. One-pass, while it is still tried, is a third of
   the lists' cost a character, and worth the search DFAs' two passes
   before it; and groups that follow from where a literal is
   (%LITERAL-GROUPS) cost a character search.

   Asked at every search that wants groups and whose regex is not OFF
   (THOMPSON-RUN asks that itself, one load). So what the pattern alone
   decides turns the regex OFF the first time it is asked: an anchored
   pattern, and one whose groups follow from a literal, whatever
   *LITERAL-GROUPS-ENABLED* says then or later. (\\w+) (\\d+), whose groups
   follow from its space, paid 14 ns a match for the asking, twice a match,
   before (2026-10-11).

   A regex that is not warm is not asked about its literal: whether the
   prefix can hold it takes a class's charset (%RI-PREFIX-FREE-P), which a
   regex compiled for one short search never repays. Asked of every regex,
   a fresh (\\w+)@(\\w+) scanned over 800 characters went 64 -> 138 us."
  (cond ((compiled-thompson-regex-anchored compiled)
         (setf (compiled-thompson-regex-tracked-search-off compiled) t)
         nil)
        ((not (compiled-thompson-regex-warm compiled)) nil)
        ((let ((ri (compiled-thompson-regex-reverse-inner compiled)))
           (and ri (%ri-groups-follow-p ri)))
         (setf (compiled-thompson-regex-tracked-search-off compiled) t)
         nil)
        (t (and *tracked-search-enabled*
                (not (compiled-thompson-regex-tracked-search-off compiled))
                (not (%onepass-eligible-p compiled t))
                (%tracked-eligible-p compiled)))))

(defun %tracked-search-wanted-p (compiled)
  "Whether the next search of COMPILED, one %TRACKED-SEARCH-USABLE-P, goes
   to TRACKED-SEARCH: where the characters before its matches have been no
   more than those in them, and sixteen a match. The lists cost about 2.7
   ns a character wherever they are read; the search DFAs pass the
   characters before a match at 1 ns or less, and then the match is read
   three times, forward, backward and by the pinned lists, at 4.8 ns a
   character and 25 ns a match (2026-10-11). So the lists alone win while
   1.7 GAP < 2.1 LEN + 25. A regex's first search goes there."
  (<= (compiled-thompson-regex-search-gaps compiled)
      (+ (compiled-thompson-regex-search-lens compiled)
         (* 16 (compiled-thompson-regex-search-seen compiled)))))

(defmacro %tracked-keep (v n2 rw w rows best best-start best-end pos)
  "TRACKED-SEARCH's match in hand, when the state vector V has an :accept:
   its row kept in BEST, where its thread began in BEST-START, and POS in
   BEST-END."
  `(when (svref ,v (1+ ,n2))
     (let ((from (* ,rw (the fixnum (svref ,v ,n2)))))
       (declare (type fixnum from))
       (dotimes (c ,w) (setf (aref ,best c) (aref ,rows (+ from c))))
       (setf ,best-start (aref ,rows (+ from ,w))))
     (setf ,best-end ,pos)))

(defun tracked-search (compiled input start end)
  "THOMPSON-RUN's answer with groups for a search of INPUT[START, END),
   (values match-start match-end groups), NIL NIL NIL, or :FALLBACK: the
   leftmost-first match and its groups in one pass, by thread lists seeded
   as the Pike VM seeds a search. Until a match is in hand a thread from
   the program's start joins the list at every position, after the others;
   once one is, none does, and the pass ends when the threads ahead of the
   match have died or matched in its place. Each thread carries where it
   began in a cell of its own, so the match's start is read off the row
   that accepts.

   For matches that come close together (%TRACKED-SEARCH-WANTED-P), where
   it replaces the search DFAs' two passes and the pinned pass: G1's 155 ns
   a match were 51 and 84 of those (2026-10-11). It is no way to cross text
   with no match in it, so a pass that has read its budget of characters
   with no match in hand gives up, :FALLBACK, and is counted as a long gap:
   the search DFAs answer, and the searches after it go to them first
   until matches come close again. :FALLBACK too when the lists pass their
   budget of states, for good, or when no thread is left before a match
   (a later start may still serve: `$` alone can begin one).
   Call it only when %TRACKED-SEARCH-USABLE-P."
  (declare (type simple-string input) (type fixnum start end) (optimize speed))
  (let* ((program (compiled-thompson-regex-program compiled))
         (alphabet (program-alphabet program))
         (w (tp-row-width program))
         (rw (1+ w))
         (table (or (compiled-thompson-regex-tracked-search compiled)
                    (let ((fresh (make-tracked-table :extra 1)))
                      (or (sb-ext:compare-and-swap (compiled-thompson-regex-tracked-search compiled)
                                                   nil fresh)
                          fresh))))
         (sim (%borrow-sim compiled program))
         (rows (%tracked-rows sim program rw))
         (best (ts-best sim))
         (best-start -1)
         (best-end nil)
         (ascii (alpha-ascii alphabet))
         (n2 (* 2 (alpha-count alphabet)))
         (pos start)
         ;; twice what a match and the characters before it have come to
         (budget (+ 64 (* 2 (floor (+ (compiled-thompson-regex-search-gaps compiled)
                                      (compiled-thompson-regex-search-lens compiled))
                                   (max 1 (compiled-thompson-regex-search-seen compiled))))))
         (give-up (+ start budget))
         (first (%tracked-initial table program alphabet sim (zerop start) (= start end) w)))
    (declare (type alphabet alphabet) (type fixnum w rw n2 pos best-start budget give-up)
             (type (simple-array fixnum (*)) rows best ascii))
    (let ((outcome
            (if (eq first :dead)
                :fallback
                (%string-cases (input)
                  (let ((v (svref first 0))
                        (last nil)
                        (reps 0))
                    ;; unchecked, as TRACKED-RUN's loop: a state vector holds
                    ;; 2NC + 4, and a move's cell and source are within the
                    ;; rows and their two cells after
                    (declare (type simple-vector v) (type fixnum reps)
                             (optimize speed (safety 0)))
                    (let ((map (svref first 1)))
                      (declare (type (simple-array fixnum (*)) map))
                      (dotimes (x (length map))
                        (setf (aref rows x) (if (minusp (aref map x)) start -1))))
                    (loop
                      (when (>= pos end)
                        (%tracked-keep v n2 rw w rows best best-start best-end pos)
                        (return :done))
                      ;; no match yet, and the budget read
                      (when (and (> pos give-up) (svref v (+ n2 3))) (return :gap))
                      (let* ((ch (schar input pos))
                             (code (char-code ch))
                             (k (if (< code 128) (aref ascii code) (char-class-id alphabet ch)))
                             (slot (+ (* 2 k) (if (= (1+ pos) end) 1 0)))
                             (tr (or (svref v slot)
                                     (if (>= (hash-table-count (tkb-states table)) +tracked-max-states+)
                                         (progn (setf (compiled-thompson-regex-tracked-search-off compiled) t)
                                                (return :fallback))
                                         (let ((made (%tracked-compute table program alphabet sim v ch
                                                                       (= (1+ pos) end) w)))
                                           (%publish (svref v slot) made)
                                           made)))))
                        (declare (type fixnum k slot))
                        (when (eq tr :dead)
                          ;; with a match in hand, nothing is left to replace it
                          (%tracked-keep v n2 rw w rows best best-start best-end pos)
                          (return (if (svref v (+ n2 3)) :fallback :done)))
                        ;; an accept on the list is the match in hand, a
                        ;; later one replacing an earlier: so its row is kept
                        ;; only where the next list has none, not at every
                        ;; character of a `.*` that ends a pattern, which
                        ;; was 100 of G4's 311 ns a match
                        (unless (svref (the simple-vector (svref tr 0)) (1+ n2))
                          (%tracked-keep v n2 rw w rows best best-start best-end pos))
                        (let ((again (eq tr last)))
                          (let ((moves (if (and again (svref tr 2) (>= reps (the fixnum (svref tr 3))))
                                           (svref tr 2)
                                           (svref tr 1)))
                                (at (1+ pos)))
                            (declare (type (simple-array fixnum (*)) moves) (type fixnum at))
                            (loop for i of-type fixnum from 0 below (length moves) by 2
                                  do (let ((source (aref moves (1+ i))))
                                       (setf (aref rows (aref moves i))
                                             (if (minusp source) at (aref rows source))))))
                          (if again
                              (incf reps)
                              (setf last tr reps 1)))
                        (setf v (svref tr 0))
                        (incf pos))))))))
      (multiple-value-prog1
          (cond ((eq outcome :gap)
                 (%tracked-search-note compiled (* 4 budget) 0)
                 :fallback)
                ((eq outcome :fallback) :fallback)
                (best-end
                 (%tracked-search-note compiled (- best-start start) (- (the fixnum best-end) best-start))
                 (values best-start best-end
                         (%row-groups program (tp-capture-table program) best)))
                (t (values nil nil nil)))
        (%return-sim compiled sim)))))
