import SlispCompiler.Correctness.FullImageTerminalEvalIngressCurrentQuoteTotalSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageTerminalNilFirmwareBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- The complete outermost evaluator interface permits the real loader CALL
   stack and terminal stackTop return. Aided by Muse Spark and Codex. -/
def FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation
    (ingress : FullImageEvalIngress) (image : Image)
    (input output : AssemblyConcrete.RuntimeEvalState) (head localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (before : InputControl.State Memory) (keyboardCursor : SectorLisp.X86.Word),
    FullImageCallPre image input before.bus.machine.arch limit reserve localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch → DataBytesLoaded image before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor →
    before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image) →
    15904≤reserve → SectorLisp.X86.PtrInHeap input.eval.data.next head →
    before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
        input head localEnvironment output result observations ∧
      FullImageEvalSourceTerminalFirmwareReturn image output before final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor

theorem fullCompile_eval_ingress_nil_source_moving_terminal_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment : Ptr} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image input input
      (.atom 0) localEnvironment (.atom 0) [] worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  change some worldBefore=some worldAfter at observed
  have same := Option.some.inj observed
  subst worldAfter
  intro before keyboardCursor pre stub data keyboard entry nativeReserve _bound word platform quiet
  obtain ⟨final,count,events,run,core,bios,_observed,meaning,resultWord,returnIP,returnSP,_regs,
      common,loaded,words,resumed,firmware,memory⟩ :=
    fullCompile_eval_ingress_nil_terminal_firmware_bios_events ingress worldBefore
      SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary profiles haltProfile waitProfile
      compiled pre stub data entry nativeReserve word platform quiet
  exact ⟨final,_,events,keyboardCursor,run,core,bios,meaning,
    ⟨⟨resultWord,by change 0<32768;decide,returnIP,returnSP,common,loaded,
      fun offset _ _ => words offset,resumed⟩,firmware⟩,keyboard.memory_frame memory⟩

theorem fullCompile_eval_ingress_quote_source_moving_terminal_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment arguments result rest : Ptr} {address : Nat}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch input.eval arguments=some (result,rest))
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image input input
      (.cell address) localEnvironment result [] worldBefore worldAfter limit reserve
      environment profiles haltProfile waitProfile := by
  change some worldBefore=some worldAfter at observed
  have same := Option.some.inj observed
  subst worldAfter
  intro before keyboardCursor pre stub data keyboard entry nativeReserve bound word platform quiet
  have bounded : address<8192 := by
    change address<input.eval.data.next at bound
    exact Nat.lt_trans bound pre.representation.runtime.evaluation.heap.capacity
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨final,count,events,run,core,bios,meaning,post,finalKeyboard⟩ :=
    fullCompile_eval_ingress_current_quote_total_source_keyboard_bios_events_terminal
      ingress worldBefore SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary
      profiles haltProfile waitProfile compiled pre stub keyboard data boundary entry nativeReserve
      cell argumentCell word bounded platform quiet
  exact ⟨final,count,events,keyboardCursor,run,core,bios,meaning,post,finalKeyboard⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_nil_source_moving_terminal_keyboard_bios_implementation
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_quote_source_moving_terminal_keyboard_bios_implementation
