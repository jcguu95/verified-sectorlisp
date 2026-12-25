import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
import SlispCompiler.Correctness.FullImageNativeRamMovAction
import SlispCompiler.Correctness.FullImageGcAddWordArithmetic
import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual private keyboard ADD DI,BX fetch and arithmetic action.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardAdvanceDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .add .word (.reg .di) (.operand (.reg .bx))
  formValid:=by decide,length:=2,remaining:=[] }

theorem fullImage_keyboard_advance_read (machine : Machine)
    (loaded : FullImageKeyboardQueueCodeLoaded machine.arch)
    (cs : machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=10) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageFreshTwoEvents true machine 10) [0x01,0xdf]
      (fullImageFreshTwoConsumed machine 10) machine.arch.memory := by
  have byte10 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 10)=0x01 :=
    BitVec.eq_of_toNat_eq (loaded 10 (by decide))
  have byte11 : machine.arch.memory (SectorLisp.X86.physical fullImageKeyboardQueueSegment 11)=0xdf :=
    BitVec.eq_of_toNat_eq (loaded 11 (by decide))
  have word10 : fullImageFreshTripleWord machine 10=0xdf01 := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical fullImageKeyboardQueueSegment 10+1=SectorLisp.X86.physical fullImageKeyboardQueueSegment 11 by rfl,byte10,byte11];rfl
  have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 10)).aligned=true := by rw [cs];rfl
  simpa only [word10,show BusAccess.lowByte (0xdf01 : Word)=0x01 by rfl,show BusAccess.highByte (0xdf01 : Word)=0xdf by rfl] using
    fullImage_fresh_two_read true machine 10 fresh next owner aligned

def fullImageKeyboardAdvanceArch (st : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance st
    (SectorLisp.X86.setReg (ArithmeticBus.flagged OperandBus.ramPlatform st st.memory
      (Arithmetic.aluFlags .word .add (st.regs .di) (st.regs .bx) st.flags false)) .di
      (Arithmetic.aluResult .word .add (st.regs .di) (st.regs .bx) st.flags.carry)) 2

theorem fullImage_keyboard_advance_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageKeyboardAdvanceDecoded.instruction st st.memory
      [] (fullImageKeyboardAdvanceArch st) st.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.aluWrite .add .word (.reg .di) (.operand (.reg .bx)) st _
      st.memory st.memory st.memory st.memory (st.regs .di) (st.regs .bx) [] [] [] false rfl
      (OperandBus.Read.wordRegister .di st.memory)
      (ArithmeticBus.ReadSource.operand (.reg .bx : Operand .word) _ _ _ [] (OperandBus.Read.wordRegister .bx st.memory))
      (OperandBus.Write.wordRegister .di _ st.memory))

theorem fullImage_keyboard_advance_arch (st : ArchitecturalState) :
    fullImageKeyboardAdvanceArch st=SectorLisp.X86.execute (.alu .add (.reg .di) (.reg .bx)) 2 st := by
  unfold fullImageKeyboardAdvanceArch
  rw [fullImageGc_add_word_flags,fullImageGc_add_word_result];rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_read
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_arch
