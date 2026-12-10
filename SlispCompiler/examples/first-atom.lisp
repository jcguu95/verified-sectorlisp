(PROGRAM
  ((FF (X)
     (COND ((ATOM X) X)
           ((QUOTE T) (FF (CAR X))))))
  (FF (QUOTE ((A) B C))))
