(PROGRAM ((F (X) (COND ((ATOM X) X) ((QUOTE T) (G (CAR X))))) (G (X) (F X))) (F (QUOTE (((A))))))
