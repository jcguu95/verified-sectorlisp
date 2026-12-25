import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageEvlisNilResourceKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvalSourceFrontierLocalResourceKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageSourceEvlisLocalResourceFirmwareBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Original source/resource Evlis return with its actual final keyboard cursor.
Aided by Muse Spark and Codex. -/
def FullImageEvlisLocalResourceMovingKeyboardBiosGoal (image : Image) (limit : Nat)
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
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic items localEnvironment output value observations ∧
      FullImageEvalSourceLiveFirmwareReturn image output before final limit (15904+reserve+spareReserve) localEnvironment value ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor

def FullImageEvalSourceFrontierLocalResourceMovingKeyboardBiosRefine (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (ingress : FullImageEvalIngress) (input output : AssemblyConcrete.RuntimeEvalState)
    (expression localEnvironment result : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (sourceReserve spareReserve : Nat),
    SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment output result observations sourceReserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input → FullImageSourceFrontier image input →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
      worldBefore worldAfter limit (15904+sourceReserve+spareReserve) environment profiles haltProfile waitProfile

theorem FullImageEvlisLocalResourceKeyboardBiosGoal.to_moving
    {image : Image} {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile}
    {waitProfile : InputControl.WaitResumeProfile} {input output : AssemblyConcrete.RuntimeEvalState}
    {items localEnvironment value : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (fixed : FullImageEvlisLocalResourceKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations reserve worldBefore worldAfter) :
    FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations reserve worldBefore worldAfter := by
  intro spare before cursor pre stub data keyboard entry word bound capacity frontier invariant upper platform quiet
  obtain ⟨final,count,events,run,core,bios,meaning,returned,loaded,finalKeyboard⟩ :=
    fixed spare before cursor pre stub data keyboard entry word bound capacity frontier invariant upper platform quiet
  exact ⟨final,count,events,cursor,run,core,bios,meaning,returned,loaded,finalKeyboard⟩

theorem fullCompile_evlis_nil_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {limit : Nat} {environment : InterruptLifecycle.Environment Memory}
    {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile}
    {waitProfile : InputControl.WaitResumeProfile} (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    (input : AssemblyConcrete.RuntimeEvalState) (localEnvironment : Ptr) :
    ∀ world after, SectorLisp.X86.observeBiosEvents world []=some after →
      FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
        input input (.atom 0) localEnvironment (.atom 0) [] 16 world after := by
  intro world after observed
  exact (fullCompile_evlis_nil_resource_keyboard_bios_goal auxiliary compiled input localEnvironment world after observed).to_moving
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageEvlisLocalResourceKeyboardBiosGoal.to_moving
#print axioms SlispCompiler.Correctness.fullCompile_evlis_nil_resource_moving_keyboard_bios_goal

