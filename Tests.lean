import SlispCompiler

open SlispCompiler

def cases : List (String × String × String) := [
  ("nil", "NIL", "NIL"),
  ("symbol quote", "(QUOTE A)", "A"),
  ("numeric symbol", "(QUOTE 123)", "123"),
  ("quoted nested list", "(QUOTE (A (B)))", "(A . ((B . NIL) . NIL))"),
  ("car", "(CAR (QUOTE (A B)))", "A"),
  ("cdr", "(CDR (QUOTE (A B)))", "(B . NIL)"),
  ("cons", "(CONS (QUOTE A) (QUOTE B))", "(A . B)"),
  ("atom nil", "(ATOM NIL)", "T"),
  ("atom list", "(ATOM (QUOTE (A)))", "NIL"),
  ("eq symbol", "(EQ (QUOTE A) (QUOTE A))", "T"),
  ("eq different", "(EQ (QUOTE A) (QUOTE B))", "NIL"),
  ("eq fresh cells", "(EQ (CONS (QUOTE A) NIL) (CONS (QUOTE A) NIL))", "NIL"),
  ("branch false then true", "(COND (NIL (QUOTE WRONG)) ((QUOTE T) (QUOTE RIGHT)))", "RIGHT"),
  ("branch short circuit", "(COND ((QUOTE T) (QUOTE RIGHT)) ((CAR NIL) (QUOTE WRONG)))", "RIGHT"),
  ("zero parameter function", "(PROGRAM ((F () (QUOTE A))) (F))", "A"),
  ("function parameter", "(PROGRAM ((F (X) (CAR X))) (F (QUOTE (A B))))", "A"),
  ("parameter order", "(PROGRAM ((F (X Y) (CONS X Y))) (F (QUOTE A) (QUOTE B)))", "(A . B)"),
  ("free variable dynamic lookup", "(PROGRAM ((F (X) (G)) (G () X)) (F (QUOTE A)))", "A"),
  ("variable shadow and restore", "(PROGRAM ((F (X) (CONS (G (QUOTE B)) X)) (G (X) X)) (F (QUOTE A)))", "(B . A)"),
  ("recursive first atom", "(PROGRAM ((FF (X) (COND ((ATOM X) X) ((QUOTE T) (FF (CAR X)))))) (FF (QUOTE ((A) B C))))", "A"),
  ("recursive list copy", "(PROGRAM ((COPY (X) (COND ((EQ X NIL) NIL) ((QUOTE T) (CONS (CAR X) (COPY (CDR X))))))) (COPY (QUOTE (A B C))))", "(A . (B . (C . NIL)))"),
  ("mutual recursion", "(PROGRAM ((F (X) (COND ((ATOM X) X) ((QUOTE T) (G (CAR X))))) (G (X) (F X))) (F (QUOTE (((A))))))", "A"),
  ("shared argument identity", "(PROGRAM ((F (X) (EQ X X))) (F (CONS (QUOTE A) NIL)))", "T"),
  ("shared returned aliases and GC", "(PROGRAM ((F (X) (CONS X X))) (F (CONS (QUOTE A) NIL)))", "((A . NIL) . (A . NIL))"),
  ("GC aliases distinguished by EQ", "(PROGRAM ((F (X) (CONS X X)) (G (Y) (EQ (CAR Y) (CDR Y)))) (G (F (CONS (QUOTE A) NIL))))", "NIL"),
  ("old quoted aliases keep identity", "(PROGRAM ((F (X) (CONS X X)) (G (Y) (EQ (CAR Y) (CDR Y)))) (G (F (QUOTE (A)))))", "T")
]

def rejected : List (String × String) := [
  ("primitive arity", "(CONS NIL)"),
  ("undefined function", "(MISSING NIL)"),
  ("function arity", "(PROGRAM ((F (X) X)) (F))"),
  ("duplicate parameter", "(PROGRAM ((F (X X) X)) (F NIL NIL))"),
  ("function shadow", "(PROGRAM ((F (G) G) (G () NIL)) (F NIL))"),
  ("escaping function value", "(PROGRAM ((F () NIL)) F)"),
  ("duplicate function", "(PROGRAM ((F () NIL) (F () NIL)) (F))"),
  ("read", "(READ)"), ("print", "(PRINT NIL)"),
  ("lambda value", "(LAMBDA (X) X)"),
  ("computed function", "((LAMBDA (X) X) NIL)"),
  ("string", "(QUOTE \"HELLO\")"),
  ("dotted input", "(QUOTE (A . B))"),
  ("missing close", "(QUOTE A"), ("extra input", "NIL NIL"),
  ("empty cond", "(COND)")
]

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def compiled (text : String) (layout : Layout := {}) : IO Image :=
  match parse text >>= (fun p => compile p layout) with
  | .ok image => pure image
  | .error e => throw (IO.userError s!"unexpected compile error: {repr e}")

def main : IO Unit := do
  let mut total := 0
  for (name,text,expected) in cases do
    let image ← compiled text
    for mode in [0,1,2] do
      let auxiliary := fun n => if mode == 0 then false else if mode == 1 then true else n%2 == 0
      let result := do
        let execution ← runMachine image auxiliary 500000 (loadImage image) 0 0
        let actual ← compareSource image execution
        if actual != expected then throw s!"expected {expected}, got {actual}"
        pure execution.instructions
      match result with
      | .error e => throw (IO.userError s!"FAIL {name}, AF mode {mode}: {e}")
      | .ok instructions =>
        IO.println s!"PASS {name}, AF mode {mode}, {instructions} instructions, {image.code.length} code bytes"
        total := total+1
  for (name,text) in rejected do
    match parse text >>= compile with
    | .error _ => IO.println s!"PASS rejected {name}"; total := total+1
    | .ok _ => throw (IO.userError s!"unexpectedly accepted {name}")
  for (name,text,errorFragment) in [
    ("unbound", "X", "unbound"),
    ("car atom", "(CAR NIL)", "expected a cons"),
    ("unmatched cond", "(COND (NIL NIL))", "no COND")] do
    let image ← compiled text
    match runMachine image (fun _ => false) 10000 (loadImage image) 0 0 with
    | .error e => require ((e.splitOn errorFragment).length > 1) s!"{name}: wrong error {e}"
    | .ok _ => throw (IO.userError s!"{name}: expected runtime error")
    IO.println s!"PASS runtime error {name}"
    total := total+1
  let p ← match parse "(CONS (QUOTE A) NIL)" with
    | .ok p => pure p | .error e => throw (IO.userError s!"{repr e}")
  let normal ← compiled "(CONS (QUOTE A) NIL)"
  let small : Layout := {heapLimit := 32768+4*(normal.initialHeap.size+1)}
  let smallImage ← match compile p small with
    | .ok i => pure i | .error e => throw (IO.userError s!"{repr e}")
  match runMachine smallImage (fun _ => false) 10000 (loadImage smallImage) 0 0 with
  | .error e => require (e == "machine heap capacity exhausted") s!"wrong heap error: {e}"
  | .ok _ => throw (IO.userError "heap limit was not checked")
  IO.println "PASS heap exhaustion"
  total := total+1
  let loop ← compiled "(PROGRAM ((LOOP () (LOOP))) (LOOP))" {stackBottom := 32740}
  match runMachine loop (fun _ => false) 10000 (loadImage loop) 0 0 with
  | .error e => require (e == "machine stack capacity exhausted") s!"wrong stack error: {e}"
  | .ok _ => throw (IO.userError "stack limit was not checked")
  IO.println "PASS stack exhaustion"
  total := total+1
  match compile p {codeLimit := 4100} with
  | .error (.capacity _) => IO.println "PASS code capacity"; total := total+1
  | _ => throw (IO.userError "code size overflow was not rejected")
  match compile p {codeLimit := 20000} with
  | .error (.invalid _) => IO.println "PASS layout overlap"; total := total+1
  | _ => throw (IO.userError "layout overlap was not rejected")
  IO.println s!"ALL {total} CHECKS PASSED; tested, not proved"
