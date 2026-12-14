;;;; ppcre-backend.lisp — cl-ppcre backend for pluggable XPath regex engine.
;;;;
;;;; Wraps the existing cl-ppcre translation layer as a backend behind
;;;; the CLOS protocol. Default backend — preserves current behavior.

(in-package #:heddle)

;;; ===================================================================
;;; Compiled type
;;; ===================================================================

(defstruct compiled-ppcre-regex
  "Compiled XPath regex using cl-ppcre backend."
  (scanner nil)              ; cl-ppcre compiled scanner
  (num-groups 0 :type fixnum)
  (pattern "" :type string))

;;; ===================================================================
;;; Translation helpers (extracted from old src/fn/regex.lisp)
;;; ===================================================================

(defun ppcre-translate-pattern (pattern &key single-line multiline)
  "Translate XPath regex pattern for cl-ppcre."
  (with-output-to-string (out)
    (let ((i 0) (len (length pattern)) (in-class nil))
      (loop while (< i len)
            for ch = (char pattern i)
            do (cond
                 ((and (char= ch #\\) (< (1+ i) len))
                  ;; Check for XML char classes
                  (let ((next (char pattern (1+ i))))
                    (cond
                      ((char= next #\i) (write-string "[\\p{L}_:]" out) (incf i 2))
                      ((char= next #\I) (write-string "[^\\p{L}_:]" out) (incf i 2))
                      ((char= next #\c) (write-string "[\\p{L}\\p{Nd}_:.\\-]" out) (incf i 2))
                      ((char= next #\C) (write-string "[^\\p{L}\\p{Nd}_:.\\-]" out) (incf i 2))
                      ;; \p{} / \P{} — strip whitespace and Is prefix
                      ((or (char= next #\p) (char= next #\P))
                       (write-char #\\ out) (write-char next out) (incf i 2)
                       (when (and (< i len) (char= (char pattern i) #\{))
                         (write-char #\{ out) (incf i)
                         (let ((name (with-output-to-string (s)
                                       (loop while (and (< i len) (char/= (char pattern i) #\}))
                                             do (write-char (char pattern i) s) (incf i)))))
                           (setf name (remove #\Space name))
                           (when (and (> (length name) 2) (string= name "Is" :end1 2))
                             (setf name (subseq name 2)))
                           (write-string name out)
                           (when (and (< i len) (char= (char pattern i) #\}))
                             (write-char #\} out) (incf i)))))
                      ;; A back-reference outside a class. Its digits are 0
                      ;; to 9 (ASCII-DIGIT-VALUE), but cl-ppcre reads a
                      ;; back-reference's digits with DIGIT-CHAR-P, which
                      ;; takes every Unicode decimal digit: `\1٣' would be
                      ;; its `\13'. heddle's parser has read it as `\1' then
                      ;; "٣", so an empty group keeps the ٣ out (plan-1052).
                      ((and (not in-class) (ascii-digit-value next))
                       (write-char ch out) (write-char next out) (incf i 2)
                       (loop while (and (< i len) (ascii-digit-value (char pattern i)))
                             do (write-char (char pattern i) out) (incf i))
                       (when (and (< i len) (digit-char-p (char pattern i)))
                         (write-string "(?:)" out)))
                      (t (write-char ch out) (write-char next out) (incf i 2)))))
                 ((and (char= ch #\[) (not in-class))
                  (setf in-class t) (write-char ch out) (incf i))
                 ((and (char= ch #\]) in-class)
                  (setf in-class nil) (write-char ch out) (incf i))
                 (in-class (write-char ch out) (incf i))
                 ((and (char= ch #\.) (not single-line))
                  (write-string "[^\\n\\r]" out) (incf i))
                 ((and (char= ch #\^) (not multiline))
                  (write-string "\\A" out) (incf i))
                 ((and (char= ch #\$) (not multiline))
                  (write-string "\\z" out) (incf i))
                 (t (write-char ch out) (incf i)))))))

(defun ppcre-count-groups (pattern)
  "Count capturing groups in a regex pattern."
  (let ((count 0) (i 0) (len (length pattern)))
    (loop while (< i len)
          for ch = (char pattern i)
          do (cond ((and (char= ch #\\) (< (1+ i) len)) (incf i 2))
                   ((and (char= ch #\() (< (1+ i) len)
                         (not (char= (char pattern (1+ i)) #\?)))
                    (incf count) (incf i))
                   (t (incf i))))
    count))

;;; ===================================================================
;;; Compile
;;; ===================================================================

(defmethod compile-xpath-regex-with-backend
    ((backend (eql :ppcre)) pattern &key case-insensitive multiline single-line
                                         extended quote)
  (let* ((translated (if quote
                         (cl-ppcre:quote-meta-chars pattern)
                         (ppcre-translate-pattern pattern
                           :single-line single-line :multiline multiline)))
         (scanner (cl-ppcre:create-scanner translated
                    :single-line-mode single-line
                    :multi-line-mode multiline
                    :case-insensitive-mode case-insensitive
                    :extended-mode extended)))
    (make-compiled-ppcre-regex
      :scanner scanner
      :num-groups (ppcre-count-groups pattern)
      :pattern pattern)))

;;; ===================================================================
;;; Protocol methods
;;; ===================================================================

(defmethod xpath-regex-match-p ((cr compiled-ppcre-regex) input)
  (not (null (cl-ppcre:scan (compiled-ppcre-regex-scanner cr) input))))

(defmethod xpath-regex-scan ((cr compiled-ppcre-regex) input &key (start 0))
  ;; REAL-START-POS 0 is not optional. Without it cl-ppcre treats
  ;; :START as the beginning of the subject, so `^` matches THERE —
  ;; and a scan resumed at position 3 reports `^` matching at 3. XPath
  ;; anchors to the start of the whole input unless multiline is in
  ;; force, so the resume position must not be allowed to masquerade
  ;; as the string start.
  (multiple-value-bind (ms me rs re)
      (cl-ppcre:scan (compiled-ppcre-regex-scanner cr) input
                     :start start :real-start-pos 0)
    (when ms
      (let ((groups (make-array (1+ (length rs)) :initial-element nil)))
        (loop for i from 0 below (length rs)
              when (aref rs i)
              do (setf (aref groups (1+ i)) (cons (aref rs i) (aref re i))))
        (make-match-result :start ms :end me :groups groups)))))

(defmethod xpath-regex-scan-all ((cr compiled-ppcre-regex) input)
  (let ((scanner (compiled-ppcre-regex-scanner cr))
        (results nil) (pos 0) (len (length input)))
    (loop while (<= pos len)
          do (multiple-value-bind (ms me rs re)
                 (cl-ppcre:scan scanner input :start pos :real-start-pos 0)
               (if ms
                   (let ((groups (make-array (1+ (length rs)) :initial-element nil)))
                     (loop for i from 0 below (length rs)
                           when (aref rs i)
                           do (setf (aref groups (1+ i)) (cons (aref rs i) (aref re i))))
                     (push (make-match-result :start ms :end me :groups groups) results)
                     ;; A ZERO-WIDTH match must be stepped over from
                     ;; its OWN position, not from the resume position.
                     ;; `(max (1+ pos) me)` landed exactly ON a
                     ;; zero-width match found ahead of POS, and the
                     ;; next scan found the same one again: `$` against
                     ;; "abc" reported (3 . 3) twice, and fn:replace
                     ;; turned "abc" into "abcXX".
                     (setf pos (if (= ms me) (1+ me) me)))
                   (return))))
    (nreverse results)))

(defmethod xpath-regex-replace-all ((cr compiled-ppcre-regex) input replacement)
  (let* ((parts (parse-replacement-parts replacement
                                         (compiled-ppcre-regex-num-groups cr)))
         (matches (xpath-regex-scan-all cr input)))
    (if (null matches)
        input
        (%replace-matches (coerce input 'simple-string) matches parts))))

(defmethod xpath-regex-split ((cr compiled-ppcre-regex) input)
  (if (string= input "")
      nil
      (progn
        (when (cl-ppcre:scan (compiled-ppcre-regex-scanner cr) "")
          (error "XPath regex: pattern matches empty string in fn:tokenize"))
        (let ((matches (xpath-regex-scan-all cr input))
              (tokens nil) (pos 0))
          (dolist (m matches)
            (push (subseq input pos (match-result-start m)) tokens)
            (setf pos (match-result-end m)))
          (push (subseq input pos) tokens)
          (nreverse tokens)))))
