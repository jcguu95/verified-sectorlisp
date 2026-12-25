import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageSourceEvlisLocalResourceFirmwareBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Original complete source/resource Evlis return plus SAME keyboard.
Aided by Muse Spark and Codex. -/
def FullImageEvlisLocalResourceKeyboardBiosGoal (image : Image) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (semantic output : AssemblyConcrete.RuntimeEvalState) (items localEnvironment value : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (reserve : Nat)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ (spareReserve : Nat) (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image semantic before.bus.machine.arch limit (15904+reserve+spareReserve) localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch →
    DataBytesLoaded image before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor → before.bus.machine.arch.ip=223 →
    before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items →
    SectorLisp.X86.PtrInHeap semantic.eval.data.next items → output.eval.data.next<8192 →
    image.initialHeap.size≤semantic.eval.data.next → SectorLisp.X86.RuntimeRecursiveInvariant semantic →
    (before.bus.machine.arch.regs .sp).toNat+3<32768 → environment.platform=OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic items localEnvironment output value observations ∧
      FullImageEvalSourceLiveFirmwareReturn image output before final limit (15904+reserve+spareReserve) localEnvironment value ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor

end SlispCompiler.Correctness
