import SlispCompiler.Repl

open SlispCompiler SectorLisp SectorLisp.X86

namespace SlispCompiler.ReplTests

structure Fixture where
  name : String
  expression : String
  input : String := ""
  deriving Lean.FromJson

def compareDrivers (actual expected : BiosExecution) : Except String Unit := do
  for r in [Reg.ax,.cx,.dx,.bx,.sp,.bp,.si,.di] do
    if actual.state.regs r != expected.state.regs r then throw s!"register {repr r} mismatch"
  for s in [Segment.cs,.ds,.es,.ss] do
    if actual.state.segments s != expected.state.segments s then throw "segment mismatch"
  if actual.world ≠ expected.world then throw "world mismatch"
  if actual.events ≠ expected.events then throw "event mismatch"
  for i in List.range 65536 do
    let address := physical (actual.state.segments .ds) (BitVec.ofNat 16 i)
    if actual.state.memory address != expected.state.memory address then
      throw s!"data memory mismatch at {i}"

def interactive (image : Image) (input : String) : IO (BiosExecution × String) := do
  let keys ← IO.mkRef input.toList
  let bytes ← IO.mkRef ([] : List Byte)
  let console : Repl.Console := {
    readKey := do
      match ← keys.get with
      | [] => return none
      | c::rest => keys.set rest; return some c
    writeByte := fun byte => bytes.modify (fun output => output ++ [byte]) }
  let execution ← match ← Repl.execute image console with
    | .ok execution => pure execution
    | .error error => throw (IO.userError error)
  let remaining := String.ofList (← keys.get)
  let execution := {execution with world := {execution.world with keys := (inputWorld remaining).keys}}
  unless (← bytes.get) == execution.world.teletype.map (fun request => request.character) do
    throw (IO.userError "interactive output/event disagreement")
  return (execution,remaining)

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def run : IO Unit := do
  let mut fixtures : List Fixture := []
  for name in ["cons.lisp","recursive-first-atom.lisp"] do
    fixtures := fixtures ++ [{name := name,expression := ← IO.FS.readFile s!"tests/positive/{name}"}]
  for path in ["tests/bios-fixtures.json","tests/full-fixtures.json"] do
    let loaded : List Fixture ← match Lean.Json.parse (← IO.FS.readFile path) >>= Lean.fromJson? with
      | .ok fixtures => pure fixtures
      | .error error => throw (IO.userError error)
    fixtures := fixtures ++ loaded.filter (fun fixture =>
      ["read-list","print-dotted-pair","print-read","read-dynamic-function-body","metacircular-evaluator"].contains fixture.name)
  require (fixtures.length == 7) "missing interactive driver cases"
  for fixture in fixtures do
    let image ← match Full.compile fixture.expression with
      | .ok image => pure image
      | .error error => throw (IO.userError (reprStr error))
    let (actual,_) ← interactive image fixture.input
    let expected ← match runBiosProgram image false (fun _ => false) 500000
        (loadBiosImage image) (inputWorld fixture.input) [] 0 with
      | .ok execution => pure execution
      | .error error => throw (IO.userError error)
    match compareDrivers actual expected with
    | .ok () => pure ()
    | .error error => throw (IO.userError s!"{fixture.name}: {error}")
    IO.println s!"PASS interactive/model driver {fixture.name}"
  let first ← match Full.compile "(READ)" with
    | .ok image => pure image
    | .error error => throw (IO.userError (reprStr error))
  let (execution,_) ← interactive first "RUNTIME "
  let symbols ← match Repl.symbolsAfter first execution.state with
    | .ok symbols => pure symbols
    | .error error => throw (IO.userError error)
  let some (address,_) := symbols.records.find? (fun record => record.2 == "RUNTIME")
    | throw (IO.userError "READ name lost between rounds")
  let second ← match Full.compileWithSymbols "(QUOTE RUNTIME)" symbols with
    | .ok image => pure image
    | .error error => throw (IO.userError (reprStr error))
  let (secondExecution,_) ← interactive second ""
  require ((secondExecution.state.regs .ax).toNat == address) "intern identity changed between rounds"
  require (Repl.resultText secondExecution == "RUNTIME") "persisted name did not render"
  require (second.initialEnvironment == .atom 0) "dynamic bindings leaked between rounds"
  let after ← match Repl.symbolsAfter second secondExecution.state with
    | .ok table => pure table
    | .error error => throw (IO.userError error)
  require (after.next == symbols.next) "existing name was interned twice"
  IO.println "PASS READ names persist across rounds with fresh environment"
  let nilImage ← match Full.compileWithSymbols "NIL" after with
    | .ok image => pure image
    | .error error => throw (IO.userError (reprStr error))
  require (nilImage.initialHeap.isEmpty) "cons heap leaked into next round"
  IO.println "PASS cons heap resets between rounds"
  let exact ← match Full.compile "(QUOTE END)" >>= fun image =>
      Full.compileImage {image with layout := {image.layout with symbolLimit := 482}} with
    | .ok image => pure image
    | .error error => throw (IO.userError (reprStr error))
  let (exactExecution,_) ← interactive exact ""
  let exactSymbols ← match Repl.symbolsAfter exact exactExecution.state with
    | .ok symbols => pure symbols
    | .error error => throw (IO.userError error)
  require (exactSymbols.next == 482) "exactly full symbol table was not retained"
  IO.println "PASS exactly full atom storage is retained"
  IO.println "ALL 10 REPL DRIVER CHECKS PASSED; tested, not proved"

end SlispCompiler.ReplTests

def main : IO Unit := SlispCompiler.ReplTests.run
