import SlispCompiler.Machine
import SectorLisp.X86.ArchitectureCore

namespace SlispCompiler
open SectorLisp.X86

/- Executable test-runner storage only. Every value below is obtained from the
   unchanged instruction executor's resulting memory; no instruction result or
   Lisp operation is replaced. Retain the uncached driver for cross-checks. -/
structure MemoryCache where
  base : Memory
  bytes : Std.HashMap Nat Byte

def MemoryCache.memory (cache : MemoryCache) : Memory :=
  fun address => match cache.bytes[address.toNat]? with
    | some byte => byte
    | none => cache.base address

def wordAddresses (address : Address) : List Address := [address,address+1]

def operandWrites (st : State) : Operand → List Address
  | .reg _ => []
  | .memory ea => wordAddresses (physical (st.segments ea.segment) (effectiveOffset st ea))

def coreWrites (st : State) : SectorLisp.X86.Instruction → List Address
  | .mov destination _ => operandWrites st destination
  | .push _ | .callRelative _ => wordAddresses (physical (st.segments .ss) (st.regs .sp-2))
  | .alu op destination _ => if op = .cmp then [] else operandWrites st destination
  | .repMovsb => (List.range (st.regs .cx).toNat).map fun i =>
      physical (st.segments .es) (st.regs .di +
        (if st.flags.direction then -(BitVec.ofNat 16 i) else BitVec.ofNat 16 i))
  | _ => []

def byteWrites (st : State) : ByteLocation → List Address
  | .reg _ => []
  | .memory ea => [physical (st.segments ea.segment) (effectiveOffset st ea)]

def runtimeWrites (st : State) : RuntimeCore.Instruction → List Address
  | .base (.base (.core instruction)) => coreWrites st instruction
  | .base (.base .stosb) => [physical (st.segments .es) (st.regs .di)]
  | .moveByte destination _ => byteWrites st destination
  | .aluByte op destination _ => if op = .cmp then [] else byteWrites st destination
  | .pushSegment _ => wordAddresses (physical (st.segments .ss) (st.regs .sp-2))
  | _ => []

def architectureWrites (st : State) : ArchitectureCore.Instruction → List Address
  | .base instruction => runtimeWrites st instruction
  | .interrupt _ => (List.range 6).map fun i =>
      physical (st.segments .ss) (st.regs .sp-6+BitVec.ofNat 16 i)
  | .iret => []

/-- Eliminate accumulating register function closures by reading every
    architectural register once. All values and flags remain the actual ones. -/
def flatRegisters (st : State) : State :=
  let ax := st.regs .ax; let cx := st.regs .cx; let dx := st.regs .dx; let bx := st.regs .bx
  let sp := st.regs .sp; let bp := st.regs .bp; let si := st.regs .si; let di := st.regs .di
  let es := st.segments .es; let cs := st.segments .cs
  let ss := st.segments .ss; let ds := st.segments .ds
  {st with
    regs := fun r => match r with
      | .ax => ax | .cx => cx | .dx => dx | .bx => bx | .sp => sp | .bp => bp | .si => si | .di => di
    segments := fun s => match s with | .es => es | .cs => cs | .ss => ss | .ds => ds}

def initialMemoryCache (image : Image) (st : State) : MemoryCache := Id.run do
  let ds := BitVec.ofNat 16 image.layout.segment
  let cs := BitVec.ofNat 16 image.executionSegment
  let addresses := image.dataBytes.map (fun (i,_) => physical ds (BitVec.ofNat 16 i)) ++
    (List.range 471).map (fun i => physical ds (BitVec.ofNat 16 i)) ++
    image.runtimeCode.map (fun (i,_) => physical cs (BitVec.ofNat 16 i)) ++
    (List.range image.code.length).map (fun i => physical cs (BitVec.ofNat 16 (image.layout.codeStart+i))) ++
    wordAddresses (physical (st.segments .ss) (st.regs .sp)) ++
    [64,65,66,67,88,89,90,91,0xf0100,0xf0200].map (BitVec.ofNat 20)
  let mut bytes : Std.HashMap Nat Byte := {}
  for address in addresses do bytes := bytes.insert address.toNat (st.memory address)
  return ⟨st.memory,bytes⟩

def cacheOutput (cache : MemoryCache) (addresses : List Address) (st : State) : MemoryCache × State := Id.run do
  let mut bytes := cache.bytes
  for address in addresses do bytes := bytes.insert address.toNat (st.memory address)
  let cache : MemoryCache := ⟨cache.base,bytes⟩
  return (cache,flatRegisters (setMemory st cache.memory))

end SlispCompiler
