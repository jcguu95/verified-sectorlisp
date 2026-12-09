import SlispCompiler.FullCompiler
import SlispCompiler.BiosHarness
import SlispCompiler.Artifacts
import Lean

open SlispCompiler SectorLisp SectorLisp.X86 Lean

structure MutationSpec where
  event : Nat
  fieldPath : String
  destPath : String
  deriving FromJson, ToJson

structure FullFixture where
  name : String
  expression : String
  input : String := ""
  output : List Nat := []
  rawAX : Option Nat := none
  result : Option String := none
  rootFn : Option Nat := none
  mutations : List MutationSpec := []
  deriving FromJson, ToJson

def walk (heap : Array Cell) (root : Ptr) (path : String) : Except String Ptr := do
  let mut p := root
  for c in path.toList do
    let .cell i := p | throw "mutation path reaches an atom"
    let some (a,d) := heap[i]? | throw "mutation path outside initial heap"
    p ← if c == 'A' then pure a else if c == 'D' then pure d else throw "invalid mutation path"
  return p

def fixtureImage (fixture : FullFixture) : Result Image := do
  let image ← Full.compile fixture.expression
  match fixture.rootFn,image.sourceRoot with
  | some tag,.cell i =>
    let some (_,tail) := image.initialHeap[i]? | throw (.invalid "missing root cell")
    let heap := image.initialHeap.set! i (.atom tag,tail)
    let data := image.dataBytes ++ (wordBytes tag).zipIdx.map
      (fun (b,j) => (32768+4*i+j,BitVec.ofNat 8 b))
    Full.compileImage {image with initialHeap := heap,dataBytes := data}
  | _,_ => pure image

def fixtureMutations (image : Image) (fixture : FullFixture) : Except String (List BiosMutation) :=
  fixture.mutations.mapM fun m => do
    let last::rev := m.fieldPath.toList.reverse | throw "empty mutation field path"
    let parent ← walk image.initialHeap image.sourceRoot (String.ofList rev.reverse)
    let .cell _ := parent | throw "mutation field parent is an atom"
    let dest ← walk image.initialHeap image.sourceRoot m.destPath
    let delta ← if last == 'A' then pure 0 else if last == 'D' then pure 2 else throw "invalid mutation field"
    return ⟨m.event,pointerWord parent+delta,pointerWord dest⟩

def compareFull (image : Image) (native source : BiosExecution) : Except String Unit := do
  for r in [Reg.ax,.cx,.dx,.bp] do
    if native.state.regs r != source.state.regs r then
      throw s!"register {repr r} mismatch: native {(native.state.regs r).toNat}, source {(source.state.regs r).toNat}"
  if native.world ≠ source.world then throw s!"BIOS world mismatch: native {repr native.world}; original {repr source.world}"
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
  let image ← match fixtureImage fixture with
    | .ok image => pure image
    | .error e => throw (IO.userError s!"{fixture.name}: compile {repr e}")
  let mutations ← match fixtureMutations image fixture with
    | .ok ms => pure ms
    | .error e => throw (IO.userError s!"{fixture.name}: {e}")
  for mode in [false,true] do
    let native ← match runBiosProgramWith image false (fun _ => mode) mutations 500000 (loadBiosImage image)
        (inputWorld fixture.input) [] 0 with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"{fixture.name}: native {e}")
    let source ← match runBiosProgramWith image true (fun _ => mode) mutations 500000 (loadBiosInterpreter image)
        (inputWorld fixture.input) [] 0 with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"{fixture.name}: official {e}")
    match compareFull image native source with
      | .error e => throw (IO.userError s!"{fixture.name}: {e}")
      | .ok () => pure ()
    -- Cross-check the cache driver against the original functional-memory
    -- driver on pure recursion, GC, reader, printer and mutation paths.
    if !mode && ["cons.lisp","recursive-first-atom.lisp","read-list",
        "print-dotted-pair","evlis-saved-tail","evcon-current-clause-reread"].contains fixture.name then
      for (official,fast) in [(false,native),(true,source)] do
        let loaded := if official then loadBiosInterpreter image else loadBiosImage image
        let slow ← match runBiosProgramSlowWith image official (fun _ => mode) mutations 500000 loaded
            (inputWorld fixture.input) [] 0 with
          | .ok e => pure e
          | .error e => throw (IO.userError s!"slow-driver cross-check {fixture.name}: {e}")
        match compareFull image fast slow with
          | .ok () => pure ()
          | .error e => throw (IO.userError s!"cache-driver mismatch {fixture.name}: {e}")
        IO.println s!"PASS cache/original driver {fixture.name}, official={official}"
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
    (← IO.getStdout).flush
  IO.FS.createDirAll "build/full-oracles"
  writeImage image s!"build/full-oracles/{fixture.name}.bin"
  IO.FS.writeFile s!"build/full-oracles/{fixture.name}.fixture.json" ((toJson fixture).pretty++"\n")

def checkBoundaries : IO Unit := do
  let base ← match Full.compile "(CONS (QUOTE A) (QUOTE B))" with
    | .ok image => pure image
    | .error e => throw (IO.userError (reprStr e))
  for (name,image) in [
      ("atom encoding",{base with sourceRoot := .atom 32768}),
      ("missing cell",{base with sourceRoot := .cell base.initialHeap.size}),
      ("physical overlap",{base with layout := {base.layout with segment := 0x2000}}),
      ("stack layout",{base with layout := {base.layout with stackTop := 32772}})] do
    match Full.compileImage image with
      | .error _ => IO.println s!"PASS full rejected layout/pointer {name}"
      | .ok _ => throw (IO.userError s!"invalid full image accepted: {name}")
  let large := {base with initialHeap := Array.replicate 2048 (.atom 0,.atom 0),sourceRoot := .atom 0}
  match Full.compileImage large with
    | .error (.capacity _) => IO.println "PASS full code capacity"
    | other => throw (IO.userError s!"expected full code capacity error: {repr (other.map (fun _ => ()))}")
  IO.FS.createDirAll "build/full-errors"
  for (name,text,kind,input) in [
      ("recursive-stack","(PROGRAM ((F () (F))) (F))","stack",""),
      ("cons-heap","(CONS (QUOTE A) (QUOTE B))","heap",""),
      ("token-heap","(READ)","heap","LONG-SYMBOL-WITH-SPACE "),
      ("printer-stack","(PRINT (QUOTE ((((((((((A))))))))))))","stack",""),
      ("intern-symbol","(READ)","symbol","LONG-SYMBOL-WITH-SPACE ")] do
    let original ← match Full.compile text with
      | .ok image => pure image
      | .error e => throw (IO.userError (reprStr e))
    let layout := if name == "cons-heap" || name == "token-heap" then
      {original.layout with heapLimit := pointerWord (.cell original.initialHeap.size)+12}
      else if name == "printer-stack" then {original.layout with stackBottom := 32704}
      else if name == "intern-symbol" then {original.layout with symbolLimit := 482}
      else original.layout
    let image ← match Full.compileImage {original with layout := layout} with
      | .ok image => pure image
      | .error e => throw (IO.userError (reprStr e))
    match runBiosProgram image false (fun _ => false) 1000000 (loadBiosImage image) (inputWorld input) [] 0 with
      | .error e => unless e == s!"native full runtime {kind} exhausted" do
          throw (IO.userError s!"{name}: expected {kind} terminal, got {e}")
      | .ok _ => throw (IO.userError s!"{name}: capacity test unexpectedly succeeded")
    writeImage image s!"build/full-errors/{name}.bin"
    IO.FS.writeFile s!"build/full-errors/{name}.fixture.json" ((Json.mkObj
      [("input",toJson input),("expected_error",toJson kind)]).pretty++"\n")
    IO.println s!"PASS full runtime capacity {name}"

def main (args : List String) : IO Unit := do
  let shard ← match args with
    | [] => pure (none : Option (Nat × Nat))
    | [n,k] => match n.toNat?,k.toNat? with
      | some n,some k => if k > 0 && n < k then pure (some (n,k)) else throw (IO.userError "invalid shard")
      | _,_ => throw (IO.userError "invalid shard numbers")
    | _ => throw (IO.userError "usage: FullTests [SHARD COUNT]")
  let mut fixtures : List FullFixture := []
  for entry in (← (System.FilePath.mk "tests/positive").readDir) do
    if entry.path.extension == some "lisp" then
      let expression ← IO.FS.readFile entry.path
      let result ← IO.FS.readFile (entry.path.withExtension "expected")
      fixtures := fixtures ++ [{name := entry.fileName,expression := expression,result := some result.trimAscii.toString}]
  for name in ["anonymous-lambda","canonical-function-wrapper","function-as-argument",
      "returned-function","constructed-function","function-name-shadowing","duplicate-parameter-binding"] do
    let expression ← IO.FS.readFile s!"tests/pending/{name}.lisp"
    let result ← IO.FS.readFile s!"tests/pending/{name}.expected"
    fixtures := fixtures ++ [{name := name,expression := expression,result := some result.trimAscii.toString}]
  for file in ["tests/bios-fixtures.json","tests/full-fixtures.json"] do
    let loaded : List FullFixture ← match Json.parse (← IO.FS.readFile file) >>= fromJson? with
      | .ok fs => pure fs
      | .error e => throw (IO.userError e)
    fixtures := fixtures ++ loaded
  let mut total := 0
  let mut failures : List String := []
  for fixture in fixtures do
    let selected : Bool := match shard with
      | none => true
      | some (n,k) => fixture.name.toList.foldl (fun h c => h+c.toNat) 0 % k == n
    if selected then
      try
        check fixture
        total := total+1
      catch error =>
        let message := s!"FAIL full fixture {fixture.name}: {error}"
        IO.println message
        (← IO.getStdout).flush
        failures := message::failures
  IO.println s!"{2*total} FULL NATIVE DIFFERENTIAL CHECKS PASSED; {failures.length} fixtures failed, shard {repr shard}"
  if shard.isNone || shard.any (fun p => p.1 == 0) then
    try checkBoundaries catch error => failures := s!"FAIL full boundaries: {error}"::failures
  unless failures.isEmpty do
    throw (IO.userError s!"{failures.length} full test failures: {String.intercalate "\n" failures.reverse}")
  IO.println s!"ALL FULL TESTS PASSED, shard {repr shard}; tested, not proved"
