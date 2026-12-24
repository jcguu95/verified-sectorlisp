(PROGRAM
 ((APPEND (A B)
    (COND
     ((EQ A NIL) B)
     ((QUOTE T)
      (CONS (CAR A)
            (APPEND (CDR A) B)))))
  (FLATTEN (TREE)
    (COND
     ((EQ TREE NIL) NIL)
     ((ATOM TREE) (CONS TREE NIL))
     ((QUOTE T)
      (APPEND (FLATTEN (CAR TREE))
              (FLATTEN (CDR TREE)))))))
 (FLATTEN (QUOTE ((A B) (C (D E))))))
