import SlispCompiler.Correctness.FullImageApplyDispatchCode
import SlispCompiler.Correctness.FullImageGcPaddingAddEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplyDispatchDecoded (site : SectorLisp.X86.ApplyDispatchSite) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := match site with
    | .test => .test .word (.reg .ax) (.operand (.reg .ax))
    | .branch => .conditionalJump .ns 0xa9
  formValid := by cases site <;> trivial,length := 2,remaining := [] }

def fullImageApplyDispatchArch (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  match site with
  | .test => ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.testFlags .word (before.regs .ax) (before.regs .ax) before.flags auxiliary)) 2
  | .branch => ControlFlow.conditionalData before .ns 0xa9 2

/-- Uniform TEST flag bridge includes actual undefined AF; no flag is fixed by address. -/
theorem fullImage_apply_test_flags (left right : Word) (old : Flags) (auxiliary : Bool) :
    Arithmetic.testFlags .word left right old auxiliary =
      SectorLisp.X86.wordLogicFlags (left &&& right) old auxiliary := by
  simp [Arithmetic.testFlags,Arithmetic.logicFlags,Arithmetic.modulus,Width.bits,
    Arithmetic.lowByteParity,SectorLisp.X86.wordLogicFlags,SectorLisp.X86.evenParity,BitVec.toNat_and]
  exact ⟨rfl,rfl,rfl⟩

theorem fullImage_apply_dispatch_arch (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (st : ArchitecturalState) :
    fullImageApplyDispatchArch site auxiliary st = SectorLisp.X86.RuntimeCore.execute auxiliary
      (SectorLisp.X86.applyDispatchSiteInstruction site) 2 st := by
  cases site with
  | test => unfold fullImageApplyDispatchArch;rw [fullImage_apply_test_flags];rfl
  | branch =>
    change ControlFlow.conditionalData st .ns 0xa9 2 = SectorLisp.X86.execute (.branch .notSign 65449) 2 st
    cases sign : st.flags.sign <;> simp [ControlFlow.conditionalData,ControlFlow.branchTaken,
      ControlFlow.conditionHolds,ControlFlow.nextIP,ControlFlow.signedDisplacement,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,sign]

/-- Both TEST reads use original AX, with no data bus effect or destination write. -/
theorem fullImage_apply_dispatch_action (site : SectorLisp.X86.ApplyDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (fullImageApplyDispatchDecoded site).instruction before before.memory []
      (fullImageApplyDispatchArch site auxiliary before) before.memory := by
  cases site with
  | test =>
    apply ExecutionData.Action.arithmetic
    exact ArithmeticBus.Action.test .word (.reg .ax) (.operand (.reg .ax)) before
      before.memory before.memory before.memory (before.regs .ax) (before.regs .ax) [] [] auxiliary
      (OperandBus.Read.wordRegister .ax before.memory)
      (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .ax before.memory))
  | branch => exact ExecutionData.Action.conditional .ns 0xa9 before before.memory

end SlispCompiler.Correctness
