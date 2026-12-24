(PROGRAM
 ((FILTER (F XS)
    (COND
     ((ATOM XS) NIL)
     ((F (CAR XS))
      (CONS (CAR XS)
            (FILTER F (CDR XS))))
     ((QUOTE T)
      (FILTER F (CDR XS)))))
  (KEEP-A (X)
    (EQ X (QUOTE A))))
 (FILTER KEEP-A (QUOTE (A B A C))))
