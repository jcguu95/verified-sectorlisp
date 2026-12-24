(PROGRAM
 ((REVERSE (XS ACC)
    (COND
     ((ATOM XS) ACC)
     ((QUOTE T)
      (REVERSE (CDR XS)
               (CONS (CAR XS) ACC))))))
 (REVERSE (QUOTE (A B C D)) NIL))
