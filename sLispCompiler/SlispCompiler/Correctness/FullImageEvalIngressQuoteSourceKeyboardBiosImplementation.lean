import SlispCompiler.Correctness.FullImageEvalIngressCurrentQuoteTotalSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both actual Eval ingresses discharge the strong QUOTE source implementation
without any recursive implementation duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_quote_source_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment arguments result rest : Ptr} {address : Nat} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceKeyboardBiosImplementation ingress image semantic semantic (.cell address) localEnvironment result []
      worldBefore worldAfter limit reserve environment profiles haltProfile waitProfile := by
  change some worldBefore=some worldAfter at observed
  have same := Option.some.inj observed
  subst worldAfter
  intro child keyboardCursor pre stub data keyboard entry nativeReserve bound word upper platform quiet
  have bounded : address<8192 := by
    change address<semantic.eval.data.next at bound
    exact Nat.lt_trans bound pre.representation.runtime.evaluation.heap.capacity
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨final,count,events,run,core,bios,meaning,post,finalKeyboard⟩ :=
    fullCompile_eval_ingress_current_quote_total_source_keyboard_bios_events ingress worldBefore SectorLisp.X86.readerMachineContext ⟨0,2⟩
      auxiliary profiles haltProfile waitProfile compiled pre stub keyboard data boundary entry nativeReserve upper cell argumentCell word bounded platform quiet
  exact ⟨final,count,events,run,core,bios,post,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_quote_source_keyboard_bios_implementation
