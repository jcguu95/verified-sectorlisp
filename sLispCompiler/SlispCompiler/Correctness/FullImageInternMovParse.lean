/- Actual89FD MOV BP,DI with fresh and retained-opcode RAM fetch.
Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageKeyboardCacheMovParse
set_option autoImplicit false

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageInternMovDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.mov .word (.reg .bp) (.operand (.reg .di)),
  formValid:=by decide,length:=2,remaining:=[] }

theorem fullImage_intern_mov_decode : decode [0x89,0xfd]=.ok fullImageInternMovDecoded := rfl

def fullImageInternMovConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageInternMovEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x89 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageInternMovBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x89 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0xfd

theorem fullImage_intern_mov_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternMovEvents queued machine site) [0x89,0xfd]
      (fullImageInternMovConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0xfd at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageInternMovEvents,fullImageInternMovConsumed,Bool.false_eq_true,ite_false]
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
      simpa only [fullImageFreshOddPairByte,cursor1,byte0,low1] using fullImage_fresh_odd_pair_read machine (BitVec.ofNat 16 site) queue next owner odd aligned
  · simp only [ite_true] at queue next
    simp only [fullImageInternMovEvents,fullImageInternMovConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageInternMovParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternMovConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageInternMovEvents queued machine site
  bytes := [0x89,0xfd], decoded := fullImageInternMovDecoded
  actualParse := fullImage_intern_mov_decode
  exhausted := rfl
  read := fullImage_intern_mov_read queued machine site bytes fixed bound queue next oddQueued owner }

def fullImageInternMovArch (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg .bp) (.reg .di)) 2 st

theorem fullImage_intern_mov_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternMovDecoded.instruction
      st st.memory [] (fullImageInternMovArch st) st.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg .bp) (.operand (.reg .di)) (st.regs .di)
      st.memory st.memory st.memory [] [] (SectorLisp.X86.setReg st .bp (st.regs .di)) trivial
      (TransferBus.SourceRead.operand (.reg .di : Operand .word) (st.regs .di) st.memory st.memory []
        (OperandBus.Read.wordRegister .di st.memory))
      (OperandBus.Write.wordRegister .bp (st.regs .di) st.memory))

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_read
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_action
