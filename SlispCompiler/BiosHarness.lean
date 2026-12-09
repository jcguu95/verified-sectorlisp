import SlispCompiler.RawSource
import SlispCompiler.MemoryCache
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

structure BiosMutation where
  event : Nat
  offset : Nat
  value : Nat

def mutateBios (mutations : List BiosMutation) (event : Nat) (st : State) : State :=
  mutations.foldl (fun st m => if m.event == event then
    storeWord st .ds (BitVec.ofNat 16 m.offset) (BitVec.ofNat 16 m.value) else st) st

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

def runBiosProgramCore (image : Image) (official : Bool) (auxiliary : Nat → Bool)
    (mutations : List BiosMutation) (cache : Option MemoryCache) :
    Nat → State → BiosWorld → List BiosEvent → Nat → Except String BiosExecution
  | 0, _, _, _, _ => .error "BIOS interpreter fuel exhausted"
  | fuel+1, st, world, events, count => do
    let terminal := if official then 65520 else image.exit
    let codeSegment := if official then image.layout.segment else image.executionSegment
    if st.segments .cs == BitVec.ofNat 16 codeSegment && st.ip.toNat == terminal then
      return ⟨st,world,events,count⟩
    if !official && st.segments .cs == BitVec.ofNat 16 codeSegment then
      if st.ip.toNat == image.heapError then throw "native full runtime heap exhausted"
      if st.ip.toNat == image.stackError then throw "native full runtime stack exhausted"
      if image.symbolError.any (fun offset => st.ip.toNat == offset) then
        throw "native full runtime symbol exhausted"
    if (st.regs .sp).toNat < image.layout.stackBottom then throw "BIOS interpreter stack exhausted"
    if official && (st.regs .cx).toNat ≥ image.layout.heapLimit then throw "BIOS interpreter heap exhausted"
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
    let next := match instruction with
      | .interrupt _ => mutateBios mutations (events.length-1) next
      | _ => next
    let (cache,next) := match cache with
      | none => (none,next)
      | some cache =>
        let extra : List BiosMutation := match instruction with
          | .interrupt _ => mutations.filter (fun (m : BiosMutation) => m.event == events.length-1) | _ => []
        let addresses := architectureWrites st instruction ++ extra.flatMap
          (fun (m : BiosMutation) => wordAddresses (physical (next.segments .ds) (BitVec.ofNat 16 m.offset)))
        let (cache,next) := cacheOutput cache addresses next
        (some cache,next)
    runBiosProgramCore image official auxiliary mutations cache fuel next world events (count+1)

def runBiosProgramWith (image : Image) (official : Bool) (auxiliary : Nat → Bool)
    (mutations : List BiosMutation) (fuel : Nat) (st : State) (world : BiosWorld)
    (events : List BiosEvent) (count : Nat) : Except String BiosExecution :=
  let cache := initialMemoryCache image st
  runBiosProgramCore image official auxiliary mutations (some cache) fuel
    (flatRegisters (setMemory st cache.memory)) world events count

def runBiosProgramSlowWith (image : Image) (official : Bool) (auxiliary : Nat → Bool)
    (mutations : List BiosMutation) :=
  runBiosProgramCore image official auxiliary mutations none

def runBiosProgram (image : Image) (official : Bool) (auxiliary : Nat → Bool) :=
  runBiosProgramWith image official auxiliary []

def runBiosInterpreter (image : Image) (auxiliary : Nat → Bool) :=
  runBiosProgram image true auxiliary

def loadBiosImage (image : Image) : State := Id.run do
  let mut st := loadImage image
  for (vector,offset) in [(16,512),(22,256)] do
    let address := BitVec.ofNat 20 (4*vector)
    let memory := write16 (write16 st.memory address (BitVec.ofNat 16 offset)) (address+2) 0xf000
    let memory := storeByte memory (physical 0xf000 (BitVec.ofNat 16 offset)) 0xcf
    st := setMemory st memory
  return st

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
