import SlispCompiler.BiosHarness
import Lean

open SlispCompiler SectorLisp.X86 Lean

/-- Expected bytes include READ echo and distinguish raw machine returns from
    printed text. These are baseline tests of the source, not compiler passes. -/
structure Fixture where
  name : String
  expression : String
  input : String
  output : List Nat
  rawAX : Option Nat := none
  result : Option String := none
  deriving FromJson, ToJson

def main : IO Unit := do
  let text ← IO.FS.readFile "tests/bios-fixtures.json"
  let fixtures : List Fixture ← match Json.parse text >>= fromJson? with
    | .ok fixtures => pure fixtures
    | .error error => throw (IO.userError error)
  for fixture in fixtures do
    let image ← match rawSourceImage fixture.expression with
      | .ok image => pure image
      | .error e => throw (IO.userError s!"{fixture.name}: {repr e}")
    for mode in [false,true] do
      let result := runBiosInterpreter image (fun _ => mode) 500000
        (loadBiosInterpreter image) (inputWorld fixture.input) [] 0
      let execution ← match result with
        | .ok execution => pure execution
        | .error e => throw (IO.userError s!"{fixture.name}: {e}")
      let output := execution.world.teletype.map (fun request => request.character.toNat)
      unless output == fixture.output do
        throw (IO.userError s!"{fixture.name}: expected output {fixture.output}, got {output}")
      if let some expected := fixture.rawAX then
        unless (execution.state.regs .ax).toNat == expected do
          throw (IO.userError s!"{fixture.name}: expected AX {expected}, got {(execution.state.regs .ax).toNat}")
      if let some expected := fixture.result then
        let actual := do renderRaw execution.state (← decodePointer (execution.state.regs .ax))
        match actual with
        | .error e => throw (IO.userError s!"{fixture.name}: {e}")
        | .ok actual => unless actual == expected do
          throw (IO.userError s!"{fixture.name}: expected {expected}, got {actual}")
      unless execution.state.segments .cs == BitVec.ofNat 16 image.layout.segment do
        throw (IO.userError "BIOS did not return to the source code segment")
      unless (execution.state.regs .sp).toNat == image.layout.stackTop do
        throw (IO.userError "unbalanced BIOS return stack")
      IO.println s!"PASS source BIOS baseline {fixture.name}, AF={mode}, AX={(execution.state.regs .ax).toNat}; compiler support pending"
  IO.println s!"ALL {fixtures.length*2} SOURCE BIOS BASELINE CHECKS PASSED; not compiler correctness"
