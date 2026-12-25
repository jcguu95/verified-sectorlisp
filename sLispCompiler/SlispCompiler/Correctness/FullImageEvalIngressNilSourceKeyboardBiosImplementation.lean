import SlispCompiler.Correctness.FullImageEvalIngressNilFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both actual Eval ingresses discharge the strong NIL source implementation
without any recursive implementation duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_nil_source_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment : Ptr} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore []=some worldAfter) :
    FullImageEvalIngressSourceKeyboardBiosImplementation ingress image semantic semantic (.atom 0) localEnvironment (.atom 0) []
      worldBefore worldAfter limit reserve environment profiles haltProfile waitProfile := by
  change some worldBefore=some worldAfter at observed
  have same := Option.some.inj observed
  subst worldAfter
  intro child keyboardCursor pre stub data keyboard entry nativeReserve bound word upper platform quiet
  obtain ⟨final,dispatchCount,events,run,core,bios,observed,meaning,resultWord,returnIP,returnSP,regs,common,loaded,words,resumed,firmware,memory⟩ :=
    fullCompile_eval_ingress_nil_firmware_bios_events ingress worldBefore SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary
      profiles haltProfile waitProfile compiled pre stub data entry nativeReserve word upper platform quiet
  exact ⟨final,_,events,run,core,bios,⟨⟨resultWord,(by change 0<32768;decide),returnIP,returnSP,common,loaded,
    fun offset _ _ => words offset,resumed⟩,firmware⟩,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_nil_source_keyboard_bios_implementation
