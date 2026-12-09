import SlispCompiler.Compiler
import SlispCompiler.SourceEval
import SectorLisp.X86.RuntimeCore

namespace SlispCompiler
open SectorLisp SectorLisp.X86

def initialFlags : Flags := ⟨false,false,false,false,false,false,false,false,false⟩

def loadImage (image : Image) : State := Id.run do
  let bytes := image.code.zipIdx |>.map fun (b,i) => (image.layout.codeStart+i,b)
  let writes := image.dataBytes ++ bytes
  let base := 16*image.layout.segment
  let memory : Memory := writes.foldl
    (fun mem (offset,b) => storeByte mem (BitVec.ofNat 20 (base+offset)) b) (fun _ => 0)
  return {regs := fun r => match r with
      | .sp => BitVec.ofNat 16 image.layout.stackTop
      | .cx => BitVec.ofNat 16 (pointerWord (.cell image.initialHeap.size))
      | .dx => BitVec.ofNat 16 (pointerWord image.initialEnvironment)
      | _ => 0,
    segments := fun _ => BitVec.ofNat 16 image.layout.segment,
    ip := BitVec.ofNat 16 image.entry, flags := initialFlags, memory}

structure Execution where
  state : State
  instructions : Nat
  maxStackBytes : Nat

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
