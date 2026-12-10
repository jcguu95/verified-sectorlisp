import SlispInterpreter.API

open SectorLisp SectorLisp.Interpreter Lean

def assertThat (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)
  IO.println s!"PASS source unit {label}"

def errorIs (result : Except String α) (expected : String) : Bool :=
  match result with | .error e => e == expected | .ok _ => false

def run (text : String) (state : State := initialState) : Except String (Ptr × State) := do
  let (root,state) ← prepare text state
  let (result,state) := (eval silent root (.atom 0)).run state
  return (← result,state)

def main : IO Unit := do
  let minimal : Except String Fixture := fromJson? (Json.mkObj [("name",toJson "minimal"),("expression",toJson "NIL")])
  assertThat "JSON fixture defaults" (minimal.toOption.any (fun f => f.input.isEmpty && f.output.isEmpty && f.mutations.isEmpty))
  let malformed : Except String Fixture := fromJson? (Json.mkObj [("name",toJson "bad"),("expression",toJson "NIL"),("input",toJson (42 : Nat))])
  assertThat "JSON fixture rejects wrongly typed input" malformed.toOption.isNone
  let tokens ← match tokenize "(QUOTE (a A 123 . ; \" ' !))" with
    | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "ASCII token boundaries and literal punctuation"
    (tokens == ["(","QUOTE","(","a","A","123",".",";","\"","'","!",")",")"])
  for text in ["", "(", ")", "(QUOTE A) (QUOTE B)", "(QUOTE 雪)", "(PROGRAM ((F ())) NIL)"] do
    assertThat s!"reject malformed input {text}" ((prepare text).toOption.isNone)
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
  assertThat "bounded evaluation fuel" (errorIs result "evaluation fuel exhausted")
  let (result,_) := (eval silent root (.atom 0)).run {st with heapLimit := st.heap.size}
  assertThat "heap capacity" (errorIs result "heap capacity exhausted")
  assertThat "atom capacity" ((prepare "(QUOTE LONG)" {initialState with atomLimit := 478}).toOption.isNone)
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
  let old : Cell := (.atom 4,.atom 0)
  let shared : Cell := (.atom 478,.atom 0)
  let st := {initialState with heap := #[old,shared,(.cell 1,.cell 1)]}
  let (result,copied) := (collect (m := Id) 1 (.cell 2)).run st
  assertThat "car-first GC duplicates new shared cells"
    (result.toOption == some (.cell 3) && copied.heap == #[old,shared,shared,(.cell 1,.cell 2)])
  let (result,kept) := (collect (m := Id) 1 (.cell 0)).run st
  assertThat "GC retains old pointer identity and drops scratch"
    (result.toOption == some (.cell 0) && kept.heap == #[old])
  let cyclic := {initialState with heap := #[(.cell 0,.atom 0)],fuel := 30}
  let (result,_) := (collect (m := Id) 0 (.cell 0)).run cyclic
  assertThat "cyclic GC terminates with explicit fuel error" (errorIs result "evaluation fuel exhausted")
  let (result,_) := (printObject silent (.cell 0) ⟨28,0⟩).run cyclic
  assertThat "cyclic printer terminates with explicit fuel error" (errorIs result "evaluation fuel exhausted")
  let (root,initial) ← match setup {name := "partial",expression := "(CONS (READ) (READ))",input := "NEW "} with
    | .ok v => pure v | .error e => throw (IO.userError e)
  let (result,partialState) := (eval silent root (.atom 0)).run initial
  assertThat "EOF retains completed intern and ordered output"
    (errorIs result "EOF during READ" && partialState.records.any (fun r => r.2 == "NEW") &&
      partialState.output == [78,69,87,32])
  let (root,initial) ← match setup {name := "limit",expression := "(READ)",input := "NEW "} with
    | .ok v => pure v | .error e => throw (IO.userError e)
  let (result,_) := (eval silent root (.atom 0)).run {initial with atomLimit := initial.finish}
  assertThat "READ atom storage limit" (errorIs result "atom storage exhausted")
  assertThat "raw pointer word rejects unaligned cells" ((decodeWord 32769).toOption.isNone)
  assertThat "raw pointer word round-trips an aligned cell" ((decodeWord 32772).toOption == some (.cell 1))
  assertThat "invalid heap fetch is explicit" ((fetchState initialState (.cell 100)).toOption.isNone)
  assertThat "invalid atom field fetch is explicit" ((fetchState initialState (.atom 32767)).toOption.isNone)
  let (_,state3) ← match run "(QUOTE OTHER)" state2 with | .ok v => pure v | .error e => throw (IO.userError e)
  assertThat "new rounds append atom table without duplicating names"
    (state3.finish > state2.finish && state3.records.countP (fun r => r.2 == "PERSISTENT") == 1)
  let (root,initial) ← match prepare "(PROGRAM ((F () (F))) (F))" with
    | .ok v => pure v | .error e => throw (IO.userError e)
  let (result,_) := (eval silent root (.atom 0)).run {initial with fuel := 200}
  assertThat "recursive program fuel exhaustion" (errorIs result "evaluation fuel exhausted")
  let longName := String.ofList (List.replicate 254 'N')
  let (root,initial) ← match setup {name := "byte-cache",expression := "(CONS (READ) (READ))",input := longName++" B "} with
    | .ok v => pure v | .error e => throw (IO.userError e)
  let (result,final) := (eval silent root (.atom 0)).run initial
  let expected := "("++longName++" . "++String.singleton (Char.ofNat 255)++"B)"
  assertThat "BP-generated non-ASCII byte uses byte length in Intern"
    (result.toOption.bind (fun p => (render final p).toOption) == some expected && final.cache == 3 && final.finish == 736)
  IO.println "ALL SOURCE UNIT TESTS PASSED"
