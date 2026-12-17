import SlispCompiler.Compiler
import SlispCompiler.SourceEval
import SectorLisp.X86.RuntimeCore
import SectorLisp.X86.Binary

namespace SlispCompiler
open SectorLisp SectorLisp.X86

def initialFlags : Flags := ⟨false,false,false,false,false,false,false,false,false⟩

/-- The exact ordered physical byte writes performed by `loadImage`.  Keeping
    this list explicit lets the loader proof reason about the executable
    implementation rather than a second, specification-only loader. -/
def loadImageWrites (image : Image) : List (Nat × Byte) :=
  let bytes := image.code.zipIdx.map fun (byte,index) =>
    (image.layout.codeStart+index,byte)
  let dataBase := 16*image.layout.segment
  let codeBase := 16*image.executionSegment
  image.dataBytes.map (fun (offset,byte) => (dataBase+offset,byte)) ++
    (image.runtimeCode ++ bytes).map (fun (offset,byte) => (codeBase+offset,byte))

/-- Hash table obtained by applying `loadImageWrites` in order. -/
def loadImageTable (image : Image) : Std.HashMap Nat Byte :=
  (loadImageWrites image).foldl
    (fun table write => table.insert write.1 write.2) {}

def loadImage (image : Image) : State := Id.run do
  let memory : Memory := fun address =>
    ((loadImageTable image)[address.toNat]?).getD 0
  return {
    regs := fun r => match r with
      | .sp => BitVec.ofNat 16 image.layout.stackTop
      | .cx => BitVec.ofNat 16 (pointerWord (.cell image.initialHeap.size))
      | .dx => BitVec.ofNat 16 (pointerWord image.initialEnvironment)
      | _ => 0
    segments := fun s => BitVec.ofNat 16 (if s = .cs then image.executionSegment else image.layout.segment)
    ip := BitVec.ofNat 16 image.entry
    flags := initialFlags
    memory := memory }

structure Execution where
  state : State
  instructions : Nat
  maxStackBytes : Nat

/-- Independent oracle: execute the unchanged pinned Sector Lisp binary itself.
    It receives the same source heap and initial environment as the compiler. -/
def loadInterpreter (image : Image) : State := Id.run do
  let initial := loadImage image
  let runtimeBytes := (Binary.bytes.take 471).toArray
  let base := 16*image.layout.segment % 1048576
  let memory : Memory := fun address =>
    let offset := (address.toNat+1048576-base) % 1048576
    if offset < runtimeBytes.size then BitVec.ofNat 8 runtimeBytes[offset]!
    else initial.memory address
  let st := setMemory initial memory
  let st := setReg (setReg (setReg st .ax (BitVec.ofNat 16 (pointerWord image.sourceRoot))) .bx 2)
    .sp (BitVec.ofNat 16 (image.layout.stackTop-2))
  let st := storeWord st .ss (st.regs .sp) 65520
  let st := {st with segments := fun s =>
    if s = .cs then BitVec.ofNat 16 image.layout.segment else st.segments s}
  return setIp st (BitVec.ofNat 16 Binary.evalOffset)

def runInterpreter (image : Image) (auxiliary : Nat → Bool) :
    Nat → State → Nat → Nat → Except String Execution
  | 0, _, _, _ => .error "interpreter instruction fuel exhausted"
  | fuel+1, st, count, maxStack => do
    if st.ip == 65520 then return ⟨st,count,maxStack⟩
    if st.ip.toNat ≥ 471 then throw s!"interpreter escaped fixed runtime at {st.ip.toNat}"
    if (st.regs .sp).toNat < image.layout.stackBottom then throw "interpreter exhausted stack"
    if (st.regs .cx).toNat ≥ image.layout.heapLimit then throw "interpreter exhausted heap"
    let some next := RuntimeCore.stepWithAuxiliary (auxiliary count) st
      | throw s!"interpreter decode failure at {st.ip.toNat}: {fetch st}"
    let depth := image.layout.stackTop-(next.regs .sp).toNat
    runInterpreter image auxiliary fuel next (count+1) (max maxStack depth)

def runMachine (image : Image) (auxiliary : Nat → Bool) :
    Nat → State → Nat → Nat → Except String Execution
  | 0, _, _, _ => .error "machine instruction fuel exhausted"
  | fuel+1, st, count, maxStack => do
    let ip := st.ip.toNat
    if ip == image.exit then return ⟨st,count,maxStack⟩
    if ip == image.heapError then throw "machine heap capacity exhausted"
    if ip == image.stackError then throw "machine stack capacity exhausted"
    if ip == image.unboundError then throw "machine unbound variable"
    if ip == image.typeError then throw "machine CAR/CDR expected a cons cell"
    if ip == image.unmatchedError then throw "machine no COND clause selected"
    if ip < image.layout.codeStart || ip ≥ image.layout.codeStart+image.code.length then
      throw "machine instruction pointer escaped the code region"
    if (st.regs .sp).toNat < image.layout.stackBottom then throw "machine stack overlaps code"
    let some next := RuntimeCore.stepWithAuxiliary (auxiliary count) st
      | throw s!"machine decode failure at {ip}: {fetch st}"
    let depth := image.layout.stackTop-(next.regs .sp).toNat
    runMachine image auxiliary fuel next (count+1) (max maxStack depth)

def decodePointer (value : Word) : Except String Ptr :=
  let n := value.toNat
  if n < 32768 then .ok (.atom n)
  else if (n-32768)%4 == 0 then .ok (.cell ((n-32768)/4))
  else .error "unaligned machine pointer"

def machineCell (st : State) (a : Nat) : Except String Cell := do
  let offset := BitVec.ofNat 16 (32768+4*a)
  return (← decodePointer (loadWord st .ds offset), ← decodePointer (loadWord st .ds (offset+2)))

def renderPointer (names : List (Nat × String)) (read : Nat → Except String Cell) :
    Nat → Ptr → Except String String
  | 0, _ => .error "result rendering depth exhausted"
  | _+1, .atom 0 => .ok "NIL"
  | _+1, .atom s => .ok ((names.find? (fun p => p.1 == s)).map Prod.snd |>.getD s!"@{s}")
  | fuel+1, .cell a => do
    let (p,q) ← read a
    return s!"({← renderPointer names read fuel p} . {← renderPointer names read fuel q})"

/-- Compare raw result identity, frontier, every live cell (including sharing),
    and preserved environment. This is stronger evidence than printed values. -/
def compareSource (image : Image) (execution : Execution) : Except String String := do
  let source : Source.State := ⟨image.initialHeap⟩
  let (source,result) ← Source.eval 4096 source image.sourceRoot image.initialEnvironment
  let actual ← decodePointer (execution.state.regs .ax)
  if actual != result then throw s!"result pointer mismatch: source {repr result}, machine {repr actual}"
  let next := (execution.state.regs .cx).toNat
  if next != pointerWord (.cell source.heap.size) then
    throw s!"heap frontier mismatch: source {source.heap.size}, machine word {next}"
  if (execution.state.regs .dx).toNat != pointerWord image.initialEnvironment then
    throw "dynamic environment was not restored"
  if (execution.state.regs .sp).toNat != image.layout.stackTop then throw "unbalanced machine stack"
  for i in List.range source.heap.size do
    let some expected := source.heap[i]? | throw "missing source live cell"
    let actual ← machineCell execution.state i
    if expected != actual then throw s!"live heap cell mismatch at {i}: {repr expected} vs {repr actual}"
  for (offset,expected) in image.dataBytes do
    if offset < image.layout.heapStart then
      let actual := execution.state.memory (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset))
      if actual != expected then throw "symbol table was overwritten"
  for (expected,i) in image.code.zipIdx do
    let actual := execution.state.memory (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 (image.layout.codeStart+i)))
    if actual != expected then throw "compiled code was overwritten"
  renderPointer image.symbols (fun a => match source.heap[a]? with
    | some pair => .ok pair | none => .error "missing source result cell") 4096 result

end SlispCompiler
