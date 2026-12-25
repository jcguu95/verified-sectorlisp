import SlispCompiler.Correctness.FullImageTerminalEvalIngressSymbolFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Arbitrary source Assoc and both actual Eval ingresses discharge the
strong symbol keyboard implementation without a recursive duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_symbol_source_moving_terminal_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {symbol limit reserve : Nat} {localEnvironment result : Ptr} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nonzero : symbol≠0)
    (association : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image semantic semantic (.atom symbol) localEnvironment result []
      worldBefore worldAfter limit reserve environment profiles haltProfile waitProfile := by
  change some worldBefore=some worldAfter at observed
  have same := Option.some.inj observed
  subst worldAfter
  intro before keyboardCursor pre stub data keyboard entry nativeReserve bound word platform quiet
  change symbol<32768 at bound
  obtain ⟨final,dispatchCount,misses,events,run,core,bios,observed,meaning,resultWord,resultBound,returnIP,returnSP,
    common,loaded,words,resumed,firmware,memory⟩ :=
    fullCompile_eval_ingress_symbol_firmware_bios_events_terminal ingress worldBefore SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary
      profiles haltProfile waitProfile compiled association pre stub data entry nativeReserve nonzero bound word platform quiet
  exact ⟨final,_,events,keyboardCursor,run,core,bios,meaning,⟨⟨resultWord,resultBound,returnIP,returnSP,common,loaded,
    fun offset _ _ => words offset,resumed⟩,firmware⟩,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_symbol_source_moving_terminal_keyboard_bios_implementation
