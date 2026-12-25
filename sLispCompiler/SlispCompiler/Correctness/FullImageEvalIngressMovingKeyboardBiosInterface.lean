import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageEvalIngressNilSourceKeyboardBiosImplementation
import SlispCompiler.Correctness.FullImageEvalIngressQuoteSourceKeyboardBiosImplementation

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/- The recursive Eval interface records the actual final private keyboard
   cursor. Its return retains the original environment, caller stack words,
   source result, data, firmware and resources. Existing fixed-cursor NIL and
   QUOTE proofs embed without executing or rebuilding their implementations.
   Aided by Muse Spark and Codex. -/
def FullImageEvalIngressSourceMovingKeyboardBiosImplementation
    (ingress : FullImageEvalIngress) (image : Image)
    (input output : AssemblyConcrete.RuntimeEvalState) (head localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image input before.bus.machine.arch limit reserve localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch →
    DataBytesLoaded image before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor →
    before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image) →
    15904≤reserve → SectorLisp.X86.PtrInHeap input.eval.data.next head →
    before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head →
    (before.bus.machine.arch.regs .sp).toNat+3<32768 →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
        input head localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor

theorem FullImageEvalIngressSourceKeyboardBiosImplementation.to_moving
    {ingress : FullImageEvalIngress} {image : Image}
    {input output : AssemblyConcrete.RuntimeEvalState} {head localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (fixed : FullImageEvalIngressSourceKeyboardBiosImplementation ingress image input output
      head localEnvironment result observations worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile)
    (meaning : AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
      input head localEnvironment output result observations) :
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input output
      head localEnvironment result observations worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  intro before keyboardCursor pre stub data keyboard entry nativeReserve bound word upper platform quiet
  obtain ⟨final,count,events,run,core,bios,returned,finalKeyboard⟩ :=
    fixed before keyboardCursor pre stub data keyboard entry nativeReserve bound word upper platform quiet
  exact ⟨final,count,events,keyboardCursor,run,core,bios,meaning,returned,finalKeyboard⟩

theorem fullCompile_eval_ingress_nil_source_moving_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment : Ptr} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input input
      (.atom 0) localEnvironment (.atom 0) [] worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  exact (fullCompile_eval_ingress_nil_source_keyboard_bios_implementation ingress auxiliary
    profiles haltProfile waitProfile compiled observed).to_moving
    (AssemblyConcrete.Eval.nil input localEnvironment)

theorem fullCompile_eval_ingress_quote_source_moving_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment arguments result rest : Ptr} {address : Nat}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch input.eval arguments=some (result,rest))
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input input
      (.cell address) localEnvironment result [] worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  exact (fullCompile_eval_ingress_quote_source_keyboard_bios_implementation ingress auxiliary
    profiles haltProfile waitProfile compiled cell argumentCell observed).to_moving
    (AssemblyConcrete.Eval.quoted cell argumentCell)

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageEvalIngressSourceKeyboardBiosImplementation.to_moving
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_nil_source_moving_keyboard_bios_implementation
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_quote_source_moving_keyboard_bios_implementation
