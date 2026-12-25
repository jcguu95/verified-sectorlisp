import SlispCompiler.Correctness.FullImagePairlisDispatchCode
import SlispCompiler.Correctness.FullImageGcPaddingAddEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisDispatchDecoded (site : SectorLisp.X86.PairlisDispatchSite) : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := match site with
    | .test => .test .word (.reg .di) (.operand (.reg .di))
    | .branch => .conditionalJump .e 0x38
  formValid := by cases site <;> trivial,length := 2,remaining := [] }

def fullImagePairlisDispatchArch (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  match site with
  | .test => ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.testFlags .word (before.regs .di) (before.regs .di) before.flags auxiliary)) 2
  | .branch => ControlFlow.conditionalData before .e 0x38 2

/-- Uniform TEST flag bridge includes actual undefined AF; no flag is fixed by address. -/
theorem fullImage_pairlis_test_flags (left right : Word) (old : Flags) (auxiliary : Bool) :
    Arithmetic.testFlags .word left right old auxiliary =
      SectorLisp.X86.wordLogicFlags (left &&& right) old auxiliary := by
  simp [Arithmetic.testFlags,Arithmetic.logicFlags,Arithmetic.modulus,Width.bits,
    Arithmetic.lowByteParity,SectorLisp.X86.wordLogicFlags,SectorLisp.X86.evenParity,BitVec.toNat_and]
  exact ⟨rfl,rfl,rfl⟩

theorem fullImage_pairlis_dispatch_arch (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (st : ArchitecturalState) :
    fullImagePairlisDispatchArch site auxiliary st = SectorLisp.X86.RuntimeCore.execute auxiliary
      (SectorLisp.X86.pairlisDispatchSiteInstruction site) 2 st := by
  cases site with
  | test => unfold fullImagePairlisDispatchArch;rw [fullImage_pairlis_test_flags];rfl
  | branch =>
    change ControlFlow.conditionalData st .e 0x38 2 = SectorLisp.X86.execute (.branch .equal 56) 2 st
    cases zero : st.flags.zero <;> simp [ControlFlow.conditionalData,ControlFlow.branchTaken,
      ControlFlow.conditionHolds,ControlFlow.nextIP,ControlFlow.signedDisplacement,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]

/-- Both TEST reads use original DI, with no data bus effect or destination write. -/
theorem fullImage_pairlis_dispatch_action (site : SectorLisp.X86.PairlisDispatchSite)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      (fullImagePairlisDispatchDecoded site).instruction before before.memory []
      (fullImagePairlisDispatchArch site auxiliary before) before.memory := by
  cases site with
  | test =>
    apply ExecutionData.Action.arithmetic
    exact ArithmeticBus.Action.test .word (.reg .di) (.operand (.reg .di)) before
      before.memory before.memory before.memory (before.regs .di) (before.regs .di) [] [] auxiliary
      (OperandBus.Read.wordRegister .di before.memory)
      (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .di before.memory))
  | branch => exact ExecutionData.Action.conditional .e 0x38 before before.memory

end SlispCompiler.Correctness
