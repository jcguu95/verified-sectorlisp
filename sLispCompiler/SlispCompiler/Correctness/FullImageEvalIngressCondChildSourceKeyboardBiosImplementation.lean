import SlispCompiler.Correctness.FullImageEvalIngressCurrentCondChildResourceSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The actual Evcon constructors prove their reserve is at least16; both COND
Eval ingresses therefore retain the exact source conditional reserve.
Only the specific source Evcon goal is assumed. Aided by Muse Spark and Codex. -/
theorem fullImage_evcon_keyboard_resource_reserve_lower
    {policy : AssemblyConcrete.StackPolicy} {limit reserve : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {clauses localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations reserve) :
    16≤reserve := by
  cases source <;> simp only [AssemblyConcrete.evconStackReserve] <;> omega

theorem fullCompile_eval_ingress_cond_child_source_keyboard_bios_implementation
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment clauses result : Ptr} {address limit sourceReserve spareReserve : Nat}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter) :
    FullImageEvalIngressSourceKeyboardBiosImplementation ingress image semantic output (.cell address) localEnvironment result observations
      worldBefore worldAfter limit (15904+max 16 sourceReserve+spareReserve) environment profiles haltProfile waitProfile := by
  have lower := fullImage_evcon_keyboard_resource_reserve_lower source
  have exactReserve : max 16 sourceReserve=sourceReserve := Nat.max_eq_right lower
  rw [exactReserve]
  intro before keyboardCursor pre stub data keyboard entry nativeReserve bound word upper platform quiet
  have bounded : address<8192 := by
    change address<semantic.eval.data.next at bound
    exact Nat.lt_trans bound pre.representation.runtime.evaluation.heap.capacity
  obtain ⟨final,count,events,run,core,bios,meaning,post,loaded,finalKeyboard⟩ :=
    fullCompile_eval_ingress_current_cond_child_resource_source_keyboard_bios_events ingress worldBefore worldAfter auxiliary profiles haltProfile waitProfile
      compiled source observed invariant child pre stub keyboard data entry upper cell word bounded platform quiet
  exact ⟨final,count,events,run,core,bios,post,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_evcon_keyboard_resource_reserve_lower
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_cond_child_source_keyboard_bios_implementation
