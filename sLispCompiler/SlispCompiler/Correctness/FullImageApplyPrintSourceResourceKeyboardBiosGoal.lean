import SlispCompiler.Correctness.FullImageApplyPrintSourceKeyboardEvents
import SlispCompiler.Correctness.FullImageReturnedSourceApplyCallPre
import SlispCompiler.Correctness.FullImageApplyChildResourceKeyboardBiosGoal
import SectorLisp.AssemblyConcreteHeapInvariant
import SectorLisp.X86.RuntimeRecursiveInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Complete original PRINT constructs the common Apply firmware child at its
unchanged source reserve, with actual resulting DX and compatible BIOS worlds.
No implementation IH is needed. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_print_source_resource_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.print) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  obtain ⟨meaning,size,count,final,events,run,core,bios,resultWord,resultBound,returnIP,returnSP,di,returned,loaded,returnedStub,words,resumed,dx,keyboardFinal⟩ :=
    fullCompile_apply_print_source_keyboard_events worldBefore auxiliary auxiliary auxiliary profiles haltProfile waitProfile
      compiled pre stub data keyboard source kind argumentsBound operatorWord argumentWord entry platform quiet observed
  obtain ⟨extended,common⟩ := fullImage_returned_source_apply_call_pre pre meaning returned returnSP upper dx
  have heap := AssemblyConcrete.apply_heap_invariant semantic.eval.data.next meaning invariant.valid
    (SectorLisp.X86.ptr_in_heap_old functionBound) (SectorLisp.X86.ptr_in_heap_old argumentsBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _) (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have bound := SectorLisp.X86.ptrInHeap_mono heap.2.1.1 resultBound
  exact ⟨extended,final,count,events,run,core,bios,meaning,
    ⟨⟨resultWord,bound,returnIP,returnSP,common,loaded,words,resumed⟩,returnedStub⟩,loaded,keyboardFinal⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_print_source_resource_keyboard_bios_goal
