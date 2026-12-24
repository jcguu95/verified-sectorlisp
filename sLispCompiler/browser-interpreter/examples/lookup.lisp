(PROGRAM
 ((LOOKUP (NAME ENV)
    (COND
     ((ATOM ENV) (QUOTE NOT-FOUND))
     ((EQ NAME (CAR (CAR ENV)))
      (CDR (CAR ENV)))
     ((QUOTE T)
      (LOOKUP NAME (CDR ENV))))))
 (LOOKUP (QUOTE B)
         (CONS (CONS (QUOTE A) (QUOTE FIRST))
               (CONS (CONS (QUOTE B) (QUOTE SECOND))
                     NIL))))
