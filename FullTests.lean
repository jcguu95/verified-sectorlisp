import SlispCompiler.FullCompiler
import SlispCompiler.BiosHarness
import SlispCompiler.Artifacts
import Lean

open SlispCompiler SectorLisp SectorLisp.X86 Lean

structure FullFixture where
  name : String
  expression : String
  input : String := ""
  output : List Nat := []
  rawAX : Option Nat := none
  result : Option String := none
  deriving FromJson, ToJson

def compareFull (image : Image) (native source : BiosExecution) : Except String Unit := do
  for r in [Reg.ax,.cx,.dx,.bp] do
    if native.state.regs r != source.state.regs r then
      throw s!"register {repr r} mismatch: native {(native.state.regs r).toNat}, source {(source.state.regs r).toNat}"
  if native.world ≠ source.world then throw "BIOS world mismatch"
  if native.events ≠ source.events then throw "ordered BIOS event mismatch"
  if (native.state.regs .sp).toNat != image.layout.stackTop ||
      (source.state.regs .sp).toNat != image.layout.stackTop then throw "unbalanced stack"
  -- Compare the complete data view, including atom fields, new Intern names,
  -- cache scratch and every live heap byte. Stack and dead scratch are excluded.
  let frontier := (source.state.regs .cx).toNat
  for offset in List.range image.layout.symbolLimit ++
      (List.range (frontier-32768)).map (fun i => 32768+i) do
    let address := physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)
    if native.state.memory address != source.state.memory address then
      throw s!"live data byte mismatch at {offset}"
  for (b,i) in image.code.zipIdx do
    if native.state.memory (physical (BitVec.ofNat 16 image.executionSegment)
        (BitVec.ofNat 16 (image.layout.codeStart+i))) != b then throw "native code overwritten"

-- Every row checks both original bytes and compiler bytes against its golden
-- expectation. Agreement alone is insufficient when an expectation exists.
def check (fixture : FullFixture) : IO Unit := do
  let image ← match Full.compile fixture.expression with
    | .ok image => pure image
    | .error e => throw (IO.userError s!"{fixture.name}: compile {repr e}")
  for mode in [false,true] do
    let native ← match runBiosProgram image false (fun _ => mode) 500000 (loadBiosImage image)
        (inputWorld fixture.input) [] 0 with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"{fixture.name}: native {e}")
    let source ← match runBiosInterpreter image (fun _ => mode) 500000 (loadBiosInterpreter image)
        (inputWorld fixture.input) [] 0 with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"{fixture.name}: official {e}")
    match compareFull image native source with
      | .error e => throw (IO.userError s!"{fixture.name}: {e}")
      | .ok () => pure ()
    for execution in [native,source] do
      let output := execution.world.teletype.map (fun request => request.character.toNat)
      unless output == fixture.output do throw (IO.userError s!"{fixture.name}: unexpected output {output}")
      if let some expected := fixture.rawAX then
        unless (execution.state.regs .ax).toNat == expected do
          throw (IO.userError s!"{fixture.name}: expected raw AX {expected}, got {(execution.state.regs .ax).toNat}")
      if let some expected := fixture.result then
        let actual := do renderRaw execution.state (← decodePointer (execution.state.regs .ax))
        match actual with
          | .error e => throw (IO.userError s!"{fixture.name}: {e}")
          | .ok actual => unless actual == expected do
            throw (IO.userError s!"{fixture.name}: expected {expected}, got {actual}")
    IO.println s!"PASS full native/original {fixture.name}, AF={mode}, {native.instructions} native instructions"
  IO.FS.createDirAll "build/full-oracles"
  writeImage image s!"build/full-oracles/{fixture.name}.bin"
  IO.FS.writeFile s!"build/full-oracles/{fixture.name}.fixture.json" ((toJson fixture).pretty++"\n")

def main : IO Unit := do
  let mut total := 0
  for entry in (← (System.FilePath.mk "tests/positive").readDir) do
    if entry.path.extension == some "lisp" then
      let name := entry.fileName
      let expression ← IO.FS.readFile entry.path
      let result ← IO.FS.readFile (entry.path.withExtension "expected")
      check {name := name,expression := expression,result := some result}
      total := total+1
  for name in ["anonymous-lambda","canonical-function-wrapper","function-as-argument",
      "returned-function","constructed-function","function-name-shadowing","duplicate-parameter-binding"] do
    let expression ← IO.FS.readFile s!"tests/pending/{name}.lisp"
    let result ← IO.FS.readFile s!"tests/pending/{name}.expected"
    check {name := name,expression := expression,result := some result}
    total := total+1
  for file in ["tests/bios-fixtures.json","tests/full-fixtures.json"] do
    let fixtures : List FullFixture ← match Json.parse (← IO.FS.readFile file) >>= fromJson? with
      | .ok fs => pure fs
      | .error e => throw (IO.userError e)
    for fixture in fixtures do check fixture; total := total+1
  IO.println s!"ALL {2*total} FULL NATIVE DIFFERENTIAL CHECKS PASSED; tested, not proved"
