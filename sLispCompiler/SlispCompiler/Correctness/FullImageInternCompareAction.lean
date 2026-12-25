import SlispCompiler.Correctness.FullImageInternMovParse
import SlispCompiler.Correctness.FullImageCmpAlAction
import SlispCompiler.Correctness.FullImageGcStackRead
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual38 3D reads frozen DS:DI and compares it with BH. RAM bus
response, six flags and suppressed writes are explicit. Aided by Muse Spark and Codex. -/
def fullImageInternCompareDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],
  instruction:=.alu .cmp .byte (.mem ⟨.di,0,.none⟩) (.operand (.reg .bh)),
  formValid:=by decide,length:=2,remaining:=[] }
theorem fullImage_intern_compare_decode : decode [0x38,0x3d]=.ok fullImageInternCompareDecoded := rfl
def fullImageInternCompareConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageInternCompareEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x38 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageInternCompareBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x38 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0x3d

theorem fullImage_intern_compare_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCompareBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x38] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternCompareEvents queued machine site) [0x38,0x3d]
      (fullImageInternCompareConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0x3d at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageInternCompareEvents,fullImageInternCompareConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageInternCompareEvents,fullImageInternCompareConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageInternCompareParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCompareBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x38] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternCompareConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageInternCompareEvents queued machine site
  bytes := [0x38,0x3d], decoded := fullImageInternCompareDecoded
  actualParse := fullImage_intern_compare_decode
  exhausted := rfl
  read := fullImage_intern_compare_read queued machine site bytes fixed bound queue next oddQueued owner }


def fullImageInternCompareAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) (st.regs .di)
def fullImageInternCompareValue (st : ArchitecturalState) : Byte := st.memory (fullImageInternCompareAddress st)
def fullImageInternCompareBeat (st : ArchitecturalState) : BusAccess.Beat :=
  .readByte (.memory (fullImageInternCompareAddress st)) (fullImageInternCompareValue st)
def fullImageInternCompareArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st (ArithmeticBus.flagged OperandBus.ramPlatform st st.memory
    (Arithmetic.aluFlags .byte .cmp (fullImageInternCompareValue st) (SectorLisp.X86.readByteReg st .bh) st.flags false)) 2
def fullImageInternCompareInstruction : SectorLisp.X86.RuntimeCore.Instruction :=
  .aluByte .cmp (.memory ⟨some .di,none,0,.ds⟩) (.location (.reg .bh))
theorem fullImage_intern_compare_arch (st : ArchitecturalState) :
    fullImageInternCompareArch st=SectorLisp.X86.RuntimeCore.execute false fullImageInternCompareInstruction 2 st := by
  unfold fullImageInternCompareArch
  rw [fullImage_cmp_byte_flags]
  simp [fullImageInternCompareInstruction,fullImageInternCompareValue,fullImageInternCompareAddress,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.byteLocationAluData,SectorLisp.X86.readByteLocation,
    SectorLisp.X86.RuntimeCore.readByteSource,SectorLisp.X86.effectiveOffset,
    ExecutionData.advance,ControlFlow.nextIP,ArithmeticBus.flagged,OperandBus.refresh,OperandBus.ramPlatform,SectorLisp.X86.setIp,SectorLisp.X86.setFlags]
theorem fullImage_intern_compare_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternCompareDecoded.instruction
      st st.memory [fullImageInternCompareBeat st] (fullImageInternCompareArch st) st.memory := by
  have read : OperandBus.Read OperandBus.ramPlatform st (width:=.byte)
      (.memory (fullImageInternCompareAddress st)) (fullImageInternCompareValue st) st.memory
      [fullImageInternCompareBeat st] st.memory :=
    OperandBus.Read.byteMemory (platform:=OperandBus.ramPlatform) _ _ _ _ (BusAccess.RamStep.readByte _ _)
  have frozen : OperandBus.freeze st none (.mem ⟨.di,0,.none⟩ : Operand .byte)=
      .memory (fullImageInternCompareAddress st) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,fullImageInternCompareAddress]
  have leftRead : OperandBus.Read OperandBus.ramPlatform st
      (OperandBus.freeze st none (.mem ⟨.di,0,.none⟩ : Operand .byte)) (fullImageInternCompareValue st) st.memory
      [fullImageInternCompareBeat st] st.memory := by rw [frozen];exact read
  simpa only [List.append_nil,fullImageInternCompareDecoded,fullImageInternCompareArch] using
    (ExecutionData.Action.arithmetic _ _ _ _ _ _
      (ArithmeticBus.Action.compare .byte (.mem ⟨.di,0,.none⟩) (.operand (.reg .bh)) st st.memory st.memory st.memory
        (fullImageInternCompareValue st) (SectorLisp.X86.readByteReg st .bh) [fullImageInternCompareBeat st] [] leftRead
        (ArithmeticBus.ReadSource.operand (width:=.byte) (.reg .bh) _ _ _ [] (OperandBus.Read.byteRegister .bh st.memory))))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_decode
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_read
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_arch
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_action
