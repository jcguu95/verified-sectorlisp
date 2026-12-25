import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageEvalIngressSourceBiosImplementation
import SlispCompiler.Correctness.FullImageEvalSourceFirmwareReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/-- Open mutual source induction duty with loaded input firmware and proved
output firmware at the same execution endpoint. No completed child execution
is an input. This does not imply the old duty on entries without loaded BIOS.
Aided by Muse Spark and Codex. -/
def FullImageEvalIngressSourceKeyboardBiosImplementation (ingress : FullImageEvalIngress) (image : Image)
    (semantic output : AssemblyConcrete.RuntimeEvalState) (head localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (child : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image semantic child.bus.machine.arch limit reserve localEnvironment →
    FullImageTeletypeStubLoaded child.bus.machine.arch →
    DataBytesLoaded image child.bus.machine.arch →
    FullImageKeyboardEnvironment child.bus.machine.arch worldBefore keyboardCursor → child.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image) →
    15904≤reserve → SectorLisp.X86.PtrInHeap semantic.eval.data.next head →
    child.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head →
    (child.bus.machine.arch.regs .sp).toNat+3<32768 →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet child child →
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary child) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count child.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count child.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      FullImageEvalSourceFirmwareReturn image output child final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor

def FullImageEvalLocalResourceKeyboardBiosRefine (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (ingress : FullImageEvalIngress) (input output : AssemblyConcrete.RuntimeEvalState)
    (expression localEnvironment result : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (sourceReserve spareReserve : Nat),
    SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment output result observations sourceReserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
    FullImageEvalIngressSourceKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
      worldBefore worldAfter limit (15904+sourceReserve+spareReserve) environment profiles haltProfile waitProfile

end SlispCompiler.Correctness
