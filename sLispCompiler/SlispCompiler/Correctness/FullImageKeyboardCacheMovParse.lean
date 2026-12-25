import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageGetTokenBodyEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual fresh89C5 MOV BP,AX, with both RAM refill alignments.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCacheMovDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.mov .word (.reg .bp) (.operand (.reg .ax)),
  formValid:=by decide,length:=2,remaining:=[] }
def fullImageKeyboardCacheMovConsumed (machine : Machine) (site : Nat) : Machine :=
  if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)
def fullImageKeyboardCacheMovEvents (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)
def FullImageKeyboardCacheMovBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x89 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0xc5

theorem fullImage_keyboard_cache_mov_read (machine : Machine) (site : Nat)
    (bytes : FullImageKeyboardCacheMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=[])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 site) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageKeyboardCacheMovEvents machine site) [0x89,0xc5]
      (fullImageKeyboardCacheMovConsumed machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0xc5 at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  unfold fullImageKeyboardCacheMovEvents fullImageKeyboardCacheMovConsumed
  by_cases even : site%2=0
  · simp only [even,ite_true]
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=true
      rw [fullImageCode_alignment machine site fixed (by omega)];simp [even]
    simpa only [low,high] using fullImage_fresh_two_read true machine (BitVec.ofNat 16 site) queue next owner aligned
  · simp only [even,ite_false]
    have parity : site%2=1 := by omega
    have odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=false := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=false
      rw [fullImageCode_alignment machine site fixed (by omega)];simp [parity]
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned=true := by
      rw [cursor1]
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [fullImageFreshOddPairByte,cursor1,byte0,low1] using
      fullImage_fresh_odd_pair_read machine (BitVec.ofNat 16 site) queue next owner odd aligned

def fullImageKeyboardCacheMovParsed (machine : Machine) (site : Nat)
    (bytes : FullImageKeyboardCacheMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=[])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 site) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageKeyboardCacheMovConsumed machine site)
      machine.arch.memory machine.arch.memory := {
  events:=fullImageKeyboardCacheMovEvents machine site,bytes:=[0x89,0xc5],decoded:=fullImageKeyboardCacheMovDecoded,
  actualParse:=rfl,exhausted:=rfl,read:=fullImage_keyboard_cache_mov_read machine site bytes fixed bound queue next owner }
def fullImageKeyboardCacheMovArch (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg .bp) (.reg .ax)) 2 st

theorem fullImage_keyboard_cache_mov_arch (st : ArchitecturalState) :
    fullImageKeyboardCacheMovArch st=fullImageGetTokenKeyboardCached st := rfl

theorem fullImage_keyboard_cache_mov_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageKeyboardCacheMovDecoded.instruction
      st st.memory [] (fullImageKeyboardCacheMovArch st) st.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .bp) (.operand (.reg .ax)) (st.regs .ax)
      st.memory st.memory st.memory [] [] (SectorLisp.X86.setReg st .bp (st.regs .ax)) trivial
      (TransferBus.SourceRead.operand (.reg .ax : Operand .word) (st.regs .ax) st.memory st.memory []
        (OperandBus.Read.wordRegister .ax st.memory))
      (OperandBus.Write.wordRegister .bp (st.regs .ax) st.memory))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_read
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_arch
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cache_mov_action
