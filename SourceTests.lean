import SlispInterpreter.API

open SectorLisp SectorLisp.Interpreter Lean

def assertThat (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println s!"PASS source unit {label}"

def run (text : String) (state : State := initialState) : Except String (Ptr × State) := do
  let (root,state) ← prepare text state
  let (result,state) := (eval silent root (.atom 0)).run state
  return (← result,state)

def main : IO Unit := do
  let tokens ← match tokenize "(QUOTE (a A 123 . ; \" ' !))" with
    | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "ASCII token boundaries and literal punctuation"
    (tokens == ["(","QUOTE","(","a","A","123",".",";","\"","'","!",")",")"])
  for text in ["", "(", ")", "(QUOTE A) (QUOTE B)", "(QUOTE 雪)", "(PROGRAM ((F ())) NIL)"] do
    assertThat s!"reject malformed input {text}" (prepare text |>.isError)
  for (text,expected) in [
    ("NIL","NIL"),("()","NIL"),("(QUOTE T)","T"),
    ("(QUOTE (a A 123 . ;))","(a . (A . (123 . (. . (; . NIL)))))"),
    ("(CONS (QUOTE A) (QUOTE B))","(A . B)"),
    ("((WHATEVER (X) X) (QUOTE A))","A"),
    ("((LAMBDA (X X) X) (QUOTE A) (QUOTE B))","B"),
    ("((LAMBDA () (QUOTE A)) (QUOTE EXTRA))","A"),
    ("(PROGRAM ((F () X)) ((LAMBDA (X) (F)) (QUOTE DYNAMIC)))","DYNAMIC")] do
    let (p,state) ← match run text with | .ok v => pure v | .error e => throw (IO.userError s!"{text}: {e}")
    assertThat s!"evaluate {text}" ((render state p).toOption == some expected)
  for (text,error) in [("UNKNOWN","unbound variable"),("(COND)","no COND clause selected"),
    ("((LAMBDA (X) X))","insufficient argument list"),("(READ)","EOF during READ")] do
    let result := run text
    assertThat s!"explicit terminal {text}" (result.toOption.isNone &&
      (match result with | .error e => e == error | _ => false))
  let (root,st) ← match prepare "(CONS (QUOTE A) (QUOTE B))" with | .ok v => pure v | .error e => throw (IO.userError e)
  let (result,_) := (eval silent root (.atom 0)).run {st with fuel := 2}
  assertThat "bounded evaluation fuel" (result == .error "evaluation fuel exhausted")
  let (result,_) := (eval silent root (.atom 0)).run {st with heapLimit := st.heap.size}
  assertThat "heap capacity" (result == .error "heap capacity exhausted")
  assertThat "atom capacity" ((prepare "(QUOTE LONG)" {initialState with atomLimit := 478}).isError)
  let (first,state) ← match run "(QUOTE PERSISTENT)" with | .ok v => pure v | .error e => throw (IO.userError e)
  let (second,state2) ← match run "(QUOTE PERSISTENT)" state with | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "symbol identity persists across rounds" (first == second && state.finish == state2.finish)
  let (_,fresh) ← match prepare "NIL" {state2 with cache := 65,pending := 65,keys := [65],output := [65]} with
    | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "heap and reader scratch reset between rounds"
    (fresh.heap.isEmpty && fresh.cache == 0 && fresh.pending == 0 && fresh.keys.isEmpty && fresh.output.isEmpty)
  let text := "(QUOTE ("++String.intercalate " " (List.replicate 200 "A")++"))"
  let (_,large) ← match prepare text with | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "no sector size restriction" (4*large.heap.size > 512)
  IO.println "ALL SOURCE UNIT TESTS PASSED"
