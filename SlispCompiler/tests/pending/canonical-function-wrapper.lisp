((LAMBDA (FF) (FF (QUOTE ((A) B)))) (QUOTE (LAMBDA (X) (COND ((ATOM X) X) ((QUOTE T) (FF (CAR X)))))))
