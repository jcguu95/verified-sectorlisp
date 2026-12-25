import SlispCompiler.Correctness.FullImageGcPrepArithmetic
import SectorLisp.X86.InternPreparationRep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual DEC DI defines arithmetic flags and retains the old carry flag.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_dec_result (value : Word) :
    Arithmetic.unaryResult .word .dec value=value-BitVec.ofNat 16 1 := by
  exact fullImageGc_sub_word_result value (BitVec.ofNat 16 1) false
theorem fullImage_intern_dec_flags (value : Word) (old : Flags) :
    Arithmetic.unaryFlags .word .dec value old={SectorLisp.X86.aluFlags .sub value (BitVec.ofNat 16 1) old with carry:=old.carry} := by
  exact congrArg (fun f : Flags => {f with carry:=old.carry})
    (fullImageGc_sub_word_flags value (BitVec.ofNat 16 1) old)
def fullImageInternDecDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.unary .dec .word (.reg .di),
  formValid:=by decide,length:=1,remaining:=[] }
def fullImageInternDecDataArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.unaryFlags .word .dec (before.regs .di) before.flags))
    .di (Arithmetic.unaryResult .word .dec (before.regs .di))) 1
theorem fullImage_intern_dec_data_arch (before : ArchitecturalState) :
    fullImageInternDecDataArch before=SectorLisp.X86.RuntimeCore.execute false
      ((.base (.decWord .di))) 1 before := by
  unfold fullImageInternDecDataArch
  rw [fullImage_intern_dec_flags,fullImage_intern_dec_result]
  rfl
theorem fullImage_intern_dec_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageInternDecDecoded.instruction
      before before.memory [] (fullImageInternDecDataArch before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.unary .dec .word (.reg .di) before _ before.memory before.memory before.memory
      (before.regs .di) [] [] (OperandBus.Read.wordRegister .di before.memory)
      (OperandBus.Write.wordRegister .di _ before.memory))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_result
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_flags
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_data_arch
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_action
