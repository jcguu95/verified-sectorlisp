import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageEvalLocalResourceFirmwareBiosInterface
import SlispCompiler.Correctness.FullImageCurrentDataFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual Apply334 source child contract. The resulting environment is the one
produced by the source branch; the original caller/resource/BIOS contracts
are shared across all branches. Aided by Muse Spark and Codex. -/
def FullImageApplyLocalResourceKeyboardBiosGoal (image : Image) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (input output : AssemblyConcrete.RuntimeEvalState) (function values localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (sourceReserve : Nat)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ spareReserve (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image input before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch → DataBytesLoaded image before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor →
    before.bus.machine.arch.ip=334 → before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function →
    before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values →
    SectorLisp.X86.PtrInHeap input.eval.data.next function → SectorLisp.X86.PtrInHeap input.eval.data.next values →
    (before.bus.machine.arch.regs .sp).toNat+3<32768 → image.initialHeap.size≤input.eval.data.next →
    SectorLisp.X86.RuntimeRecursiveInvariant input → environment.platform=OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ extended final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) extended result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor
end SlispCompiler.Correctness
