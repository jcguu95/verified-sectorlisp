(PROGRAM
 ((COPY (X)
    (COND
     ((ATOM X) X)
     ((QUOTE T)
      (CONS (COPY (CAR X))
            (COPY (CDR X)))))))
 (COPY (QUOTE (A (B C) D))))
