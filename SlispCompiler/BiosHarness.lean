import SlispCompiler.RawSource
import SectorLisp.X86.ArchitectureCore
import SectorLisp.X86.BiosEnvironment

namespace SlispCompiler
open SectorLisp SectorLisp.X86

/- A declared test firmware profile: keyboard changes AX to the next key;
   teletype preserves registers and emits its request. All memory, saved stack
   words and other registers survive. INT and IRET use the architectural data
   actions; the service itself is an external environment, not verified BIOS. -/
structure BiosExecution where
  state : State
  world : BiosWorld
  events : List BiosEvent
  instructions : Nat

def loadBiosInterpreter (image : Image) : State := Id.run do
  let mut st := loadInterpreter image
  for (vector,offset) in [(16,512),(22,256)] do
    let address := BitVec.ofNat 20 (4*vector)
    let memory := write16 (write16 st.memory address (BitVec.ofNat 16 offset)) (address+2) 0xf000
    let memory := storeByte memory (physical 0xf000 (BitVec.ofNat 16 offset)) 0xcf
    st := setMemory st memory
  return st

def inputWorld (input : String) : BiosWorld :=
  ⟨input.toList.map (fun c => ⟨0,BitVec.ofNat 8 c.toNat⟩),[]⟩

def runBiosInterpreter (image : Image) (auxiliary : Nat → Bool) :
    Nat → State → BiosWorld → List BiosEvent → Nat → Except String BiosExecution
  | 0, _, _, _, _ => .error "BIOS interpreter fuel exhausted"
  | fuel+1, st, world, events, count => do
    if st.segments .cs == BitVec.ofNat 16 image.layout.segment && st.ip == 65520 then
      return ⟨st,world,events,count⟩
    if (st.regs .sp).toNat < image.layout.stackBottom then throw "BIOS interpreter stack exhausted"
    if (st.regs .cx).toNat ≥ image.layout.heapLimit then throw "BIOS interpreter heap exhausted"
    let some (instruction,length) := ArchitectureCore.decode (fetch st)
      | throw s!"BIOS interpreter decode failure at {st.ip.toNat}"
    let (next,world,events) ← match instruction with
      | .base instruction => pure (RuntimeCore.execute (auxiliary count) instruction length st,world,events)
      | .iret => pure (iretData st,world,events)
      | .interrupt vector => do
        let entered := interruptData st vector length (encodeFlags st.flags)
        if vector == 22 then
          if readByteReg st .ah != 0 then throw "unsupported keyboard function"
          let key::remaining := world.keys | throw "test BIOS keyboard input exhausted"
          pure (setReg entered .ax key.word,{world with keys := remaining},events++[.keyboard key])
        else if vector == 16 then
          if readByteReg st .ah != 14 then throw "unsupported video function"
          let request := teletypeRequest st
          pure (entered,{world with teletype := world.teletype++[request]},events++[.teletype request])
        else throw "unsupported BIOS vector"
    runBiosInterpreter image auxiliary fuel next world events (count+1)

def rawName (st : State) (offset : Nat) : String := Id.run do
  let mut name := ""
  for i in List.range 4096 do
    let b := st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i)))
    if b == 0 then return name
    name := name.push (Char.ofNat b.toNat)
  return name

def renderRawAux (st : State) : Nat → Ptr → Except String String
  | 0, _ => .error "raw result rendering fuel exhausted"
  | _+1, .atom 0 => .ok "NIL"
  | _+1, .atom s => .ok (rawName st s)
  | fuel+1, .cell a => do
    let (p,q) ← machineCell st a
    return s!"({← renderRawAux st fuel p} . {← renderRawAux st fuel q})"

def renderRaw (st : State) (root : Ptr) : Except String String := renderRawAux st 4096 root

end SlispCompiler
