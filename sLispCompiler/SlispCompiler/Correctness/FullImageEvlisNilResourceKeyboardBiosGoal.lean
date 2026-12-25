import SlispCompiler.Correctness.FullImageEvlisNilKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvlisLocalResourceKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Evlis NIL closes the source-resource firmware goal without any Eval duty.
Aided by Muse Spark and Codex. -/
theorem fullCompile_evlis_nil_resource_keyboard_bios_goal
    {text : String} {image : Image} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (localEnvironment : Ptr) :
    ∀ world after, SectorLisp.X86.observeBiosEvents world []=some after →
      FullImageEvlisLocalResourceKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
        semantic semantic (.atom 0) localEnvironment (.atom 0) [] 16 world after := by
  intro world after observed spareReserve before keyboardCursor pre stub data keyboard entry itemsWord itemsBound capacity staticBound invariant upper platform quiet
  have same : world=after := Option.some.inj observed
  subst after
  obtain ⟨final,events,run,core,bios,arch,source,ax,ip,sp,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_evlis_nil4_keyboard_bios_events (readerContext:=SectorLisp.X86.readerMachineContext) (printContext:=⟨0,2⟩)
      world auxiliary profiles haltProfile waitProfile compiled pre stub keyboard data entry itemsWord upper platform quiet
  have restored := pre.source_evlis_return source common sp upper
  have boundary := fullCompile_initial_stack_boundary compiled loaded restored.dataSegment
  exact ⟨final,4,events,run,core,bios,source,
    ⟨⟨ax,(by change 0<32768;decide),ip,sp,restored,boundary,fun offset above bounded => words offset,resumed⟩,returnedStub⟩,loaded,returnedKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_nil_resource_keyboard_bios_goal
