import SlispCompiler.Correctness.FullImageGcAddWordArithmetic
import SectorLisp.X86.InternPreparationRep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual INC BP defines arithmetic flags and retains the old carry flag.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_inc_result (value : Word) :
    Arithmetic.unaryResult .word .inc value=value+BitVec.ofNat 16 1 := by
  exact fullImageGc_add_word_result value (BitVec.ofNat 16 1) false
theorem fullImage_intern_inc_flags (value : Word) (old : Flags) :
    Arithmetic.unaryFlags .word .inc value old={SectorLisp.X86.aluFlags .add value (BitVec.ofNat 16 1) old with carry:=old.carry} := by
  exact congrArg (fun f : Flags => {f with carry:=old.carry})
    (fullImageGc_add_word_flags value (BitVec.ofNat 16 1) old)
def fullImageInternIncDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.unary .inc .word (.reg .bp),
  formValid:=by decide,length:=1,remaining:=[] }
def fullImageInternIncDataArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.unaryFlags .word .inc (before.regs .bp) before.flags))
    .bp (Arithmetic.unaryResult .word .inc (before.regs .bp))) 1
theorem fullImage_intern_inc_data_arch (before : ArchitecturalState) :
    fullImageInternIncDataArch before=SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.internPreparationInstruction .includeNul) 1 before := by
  unfold fullImageInternIncDataArch
  rw [fullImage_intern_inc_flags,fullImage_intern_inc_result]
  rfl
theorem fullImage_intern_inc_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternIncDecoded.instruction
      before before.memory [] (fullImageInternIncDataArch before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.unary .inc .word (.reg .bp) before _ before.memory before.memory before.memory
      (before.regs .bp) [] [] (OperandBus.Read.wordRegister .bp before.memory)
      (OperandBus.Write.wordRegister .bp _ before.memory))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_result
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_flags
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_data_arch
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_action
