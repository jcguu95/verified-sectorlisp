import SlispCompiler

open SlispCompiler

def readCorpus (directory : String) (withExpected : Bool) : IO (List (String × String × String)) := do
  let entries ← (System.FilePath.mk directory).readDir
  let mut cases := []
  for entry in entries do
    if entry.path.extension == some "lisp" then
      let input ← IO.FS.readFile entry.path
      let expected ← if withExpected then IO.FS.readFile (entry.path.withExtension "expected") else pure ""
      cases := (entry.path.fileName.getD "unknown",input,expected.trimAscii.toString)::cases
  return cases.mergeSort (fun a b => a.1 ≤ b.1)

def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def compiled (text : String) (layout : Layout := {}) : IO Image :=
  match parse text >>= (fun p => compile p layout) with
  | .ok image => pure image
  | .error e => throw (IO.userError s!"unexpected compile error: {repr e}")

def main : IO Unit := do
  let mut total := 0
  IO.FS.createDirAll "build/oracles"
  let cases ← readCorpus "tests/positive" true
  let rejected ← readCorpus "tests/rejected" false
  require (cases.length ≥ 26) "positive corpus missing cases"
  require (rejected.length ≥ 16) "rejection corpus missing cases"
  for (name,text,expected) in cases do
    let image ← compiled text
    writeImage image s!"build/oracles/{name}.bin"
    IO.FS.writeFile s!"build/oracles/{name}.expected" expected
    for mode in [0,1,2] do
      let auxiliary := fun n => if mode == 0 then false else if mode == 1 then true else n%2 == 0
      let result := do
        let execution ← runMachine image auxiliary 500000 (loadImage image) 0 0
        let actual ← compareSource image execution
        let interpreted ← runInterpreter image auxiliary 500000 (loadInterpreter image) 0 0
        let reference ← compareSource image interpreted
        if reference != actual then throw "native and pinned interpreter outputs differ"
        if actual != expected then throw s!"expected {expected}, got {actual}"
        pure execution.instructions
      match result with
      | .error e => throw (IO.userError s!"FAIL {name}, AF mode {mode}: {e}")
      | .ok instructions =>
        IO.println s!"PASS {name}, AF mode {mode}, {instructions} instructions, {image.code.length} code bytes"
        total := total+1
  for (name,text,_) in rejected do
    match parse text >>= (fun p => compile p) with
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
  for name in ["anonymous-lambda", "canonical-function-wrapper", "function-as-argument",
      "returned-function", "constructed-function", "function-name-shadowing",
      "duplicate-parameter-binding"] do
    let text ← IO.FS.readFile s!"tests/pending/{name}.lisp"
    let expected ← IO.FS.readFile s!"tests/pending/{name}.expected"
    let image ← match rawSourceImage text with
      | .ok image => pure image
      | .error e => throw (IO.userError s!"raw baseline {name}: {repr e}")
    let result := do
      let execution ← runInterpreter image (fun _ => false) 500000 (loadInterpreter image) 0 0
      compareSource image execution
    match result with
    | .error e => throw (IO.userError s!"raw full-language baseline {name}: {e}")
    | .ok actual => require (actual == expected.trimAscii.toString) s!"baseline {name}: got {actual}"
    IO.println s!"PASS source-only full-language baseline {name}; compiler support remains pending"
  let pending ← readCorpus "tests/pending" false
  IO.println s!"ALL {total} IMPLEMENTED CHECKS PASSED; {pending.length} full-language input cases remain pending, plus raw-state fixtures; tested, not proved"
