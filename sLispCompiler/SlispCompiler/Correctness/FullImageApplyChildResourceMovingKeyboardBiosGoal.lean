/- Actual Apply child contract threads the resulting private keyboard cursor.
   Its returned execution resources feed existing GC padding, independently
   of overwritten DL/DX. Result, firmware, data and caller frames remain duties.
   Old named fixed-cursor source/artifact adoption is separate and unproved.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplySourceExecutionFirmwareReturn
import SlispCompiler.Correctness.FullImageKeyboardCursorProgress
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144
def FullImageApplyLocalResourceMovingKeyboardBiosGoal (image : Image) (limit : Nat)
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
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      FullImageApplySourceExecutionFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor


def FullImageApplyLocalResourceFixedKeyboardExecutionGoal (image : Image) (limit : Nat)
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
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      FullImageApplySourceExecutionFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter keyboardCursor


theorem FullImageApplyLocalResourceFixedKeyboardExecutionGoal.to_moving
    {image : Image} {limit sourceReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {input output : AssemblyConcrete.RuntimeEvalState} {function values localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (fixed : FullImageApplyLocalResourceFixedKeyboardExecutionGoal image limit environment profiles haltProfile waitProfile
      input output function values localEnvironment result observations sourceReserve worldBefore worldAfter) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output function values localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry ax si functionBound valuesBound upper staticBound invariant platform quiet
  obtain ⟨final,count,events,run,core,bios,meaning,returned,loaded,finalKeyboard⟩ :=
    fixed spareReserve before keyboardCursor pre stub data keyboard entry ax si functionBound valuesBound upper staticBound invariant platform quiet
  exact ⟨final,count,events,keyboardCursor,run,core,bios,meaning,returned,loaded,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageApplyLocalResourceFixedKeyboardExecutionGoal.to_moving
