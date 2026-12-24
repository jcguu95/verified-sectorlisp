(PROGRAM
 ((MAP (F XS)
    (COND
     ((ATOM XS) NIL)
     ((QUOTE T)
      (CONS (F (CAR XS))
            (MAP F (CDR XS))))))
  (WRAP (X)
    (CONS X NIL)))
 (MAP WRAP (QUOTE (A B C))))
