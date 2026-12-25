import SlispCompiler.Correctness.FullImageSourceEvlisDerivationComplete
import SlispCompiler.Correctness.FullImageEvconLocalResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvlisLocalResourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both original Evcon constructors carry the loader's source frontier to
actual predicate/body/tail children through source Keeps. Their recursive
implementation hypotheses remain specific. Aided by Muse Spark and Codex. -/
def FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal (image : Image) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (input output : AssemblyConcrete.RuntimeEvalState) (clauses localEnvironment result : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (reserve : Nat)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) : Prop :=
  FullImageSourceFrontier image input →
    FullImageEvconLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output clauses localEnvironment result observations reserve worldBefore worldAfter

theorem fullCompile_evcon_selected_frontier_child_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit predicateReserve bodyReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {input tested output : AssemblyConcrete.RuntimeEvalState}
    {clauses clause rest expression payload localEnvironment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    (clauseCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch input.eval clause=some (expression,payload))
    (predicateBudget : SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment tested predicate firstEvents predicateReserve)
    (positive : predicate≠.atom 0)
    (currentCell : AssemblyLisp.fetch tested.eval clauses=some (currentClause,currentRest))
    (currentFields : AssemblyLisp.fetch tested.eval currentClause=some (ignored,bodyTail))
    (bodyFields : AssemblyLisp.fetch tested.eval bodyTail=some (body,bodyRest))
    (bodyBudget : SectorLisp.X86.RuntimeEvalResourceBudget policy limit tested body localEnvironment output result secondEvents bodyReserve)
    (predicateIH : ∀ world after spare, SectorLisp.X86.RuntimeRecursiveInvariant input →
      FullImageSourceFrontier image input →
      SectorLisp.X86.observeBiosEvents world firstEvents=some after →
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image input tested expression localEnvironment predicate firstEvents
        world after limit (15904+predicateReserve+spare) environment profiles haltProfile waitProfile)
    (bodyIH : ∀ world after spare, SectorLisp.X86.RuntimeRecursiveInvariant tested →
      FullImageSourceFrontier image tested →
      SectorLisp.X86.observeBiosEvents world secondEvents=some after →
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation .native image tested output body localEnvironment result secondEvents
        world after limit (15904+bodyReserve+spare) environment profiles haltProfile waitProfile) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore (firstEvents++secondEvents)=some worldAfter →
      FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output clauses localEnvironment result
        (firstEvents++secondEvents) (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve) worldBefore worldAfter := by
  intro worldBefore worldAfter observed frontier spare before keyboardCursor pre stub data keyboard entry upper clausesWord clausesBound invariant platform quiet
  obtain ⟨middle,firstObserved,secondObserved⟩ := fullImage_observe_bios_events_append_split observed
  have predicateSource := AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases predicateBudget)
  have bodySource := AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases bodyBudget)
  have testBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation testCell).1.1
  have heap := AssemblyConcrete.eval_heap_invariant input.eval.data.next predicateSource invariant.valid
    (SectorLisp.X86.ptr_in_heap_old testBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have testedInvariant : SectorLisp.X86.RuntimeRecursiveInvariant tested := SectorLisp.X86.runtime_recursive_invariant_transport invariant heap.1
    (AssemblyConcrete.eval_name_frame predicateSource).1 (AssemblyConcrete.eval_atomic_fields predicateSource)
  have predicateImplementation := predicateIH worldBefore middle spare invariant frontier firstObserved
  have bodyCoverage : bodyReserve≤AssemblyConcrete.evconStackReserve predicateReserve bodyReserve := by unfold AssemblyConcrete.evconStackReserve;omega
  have bodySame : 15904+bodyReserve+(AssemblyConcrete.evconStackReserve predicateReserve bodyReserve-bodyReserve+spare)=
      15904+AssemblyConcrete.evconStackReserve predicateReserve bodyReserve+spare := by omega
  have bodyImplementation := bodyIH middle worldAfter (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve-bodyReserve+spare) testedInvariant (frontier.mono heap.2.1.1) secondObserved
  rw [bodySame] at bodyImplementation
  obtain ⟨final,predicateCount,bodyCount,events,finalCursor,run,core,bios,meaning,post,loaded,finalKeyboard⟩ :=
    fullCompile_evcon_source_selected_local_resource_moving_keyboard_bios_events worldBefore middle worldAfter SectorLisp.X86.readerMachineContext ⟨0,2⟩
      auxiliary profiles haltProfile waitProfile compiled predicateSource predicateImplementation positive bodySource bodyImplementation
      pre stub keyboard data entry (by unfold AssemblyConcrete.evconStackReserve;omega) (by omega) upper
      clauseCell testCell currentCell currentFields bodyFields clausesWord clausesBound platform quiet
  exact ⟨final,_,events,finalCursor,run,core,bios,meaning,post,loaded,finalKeyboard⟩

theorem fullCompile_evcon_skipped_frontier_child_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit predicateReserve tailReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {input tested output : AssemblyConcrete.RuntimeEvalState}
    {clauses clause rest expression payload localEnvironment ignored tail result : Ptr}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    (clauseCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch input.eval clause=some (expression,payload))
    (predicateBudget : SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment tested (.atom 0) firstEvents predicateReserve)
    (currentCell : AssemblyLisp.fetch tested.eval clauses=some (ignored,tail))
    (_tailBudget : SectorLisp.X86.RuntimeEvconResourceBudget policy limit tested tail localEnvironment output result secondEvents tailReserve)
    (predicateIH : ∀ world after spare, SectorLisp.X86.RuntimeRecursiveInvariant input →
      FullImageSourceFrontier image input →
      SectorLisp.X86.observeBiosEvents world firstEvents=some after →
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image input tested expression localEnvironment (.atom 0) firstEvents
        world after limit (15904+predicateReserve+spare) environment profiles haltProfile waitProfile)
    (tailIH : ∀ world after, SectorLisp.X86.observeBiosEvents world secondEvents=some after →
      FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile tested output tail localEnvironment result
        secondEvents tailReserve world after) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore (firstEvents++secondEvents)=some worldAfter →
      FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output clauses localEnvironment result
        (firstEvents++secondEvents) (AssemblyConcrete.evconStackReserve predicateReserve tailReserve) worldBefore worldAfter := by
  intro worldBefore worldAfter observed frontier spare before keyboardCursor pre stub data keyboard entry upper clausesWord clausesBound invariant platform quiet
  obtain ⟨middleWorld,firstObserved,secondObserved⟩ := fullImage_observe_bios_events_append_split observed
  have predicateSource := AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases predicateBudget)
  have testBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation testCell).1.1
  have heap := AssemblyConcrete.eval_heap_invariant input.eval.data.next predicateSource invariant.valid
    (SectorLisp.X86.ptr_in_heap_old testBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have testedInvariant : SectorLisp.X86.RuntimeRecursiveInvariant tested := SectorLisp.X86.runtime_recursive_invariant_transport invariant heap.1
    (AssemblyConcrete.eval_name_frame predicateSource).1 (AssemblyConcrete.eval_atomic_fields predicateSource)
  have predicateImplementation := predicateIH worldBefore middleWorld spare invariant frontier firstObserved
  obtain ⟨middle,predicateCount,prefixEvents,predicateCursor,prefixRun,prefixCore,prefixBios,middleIP,tailWord,tailBound,middleSP,middleCommon,
    middleData,middleBoundary,prefixWords,prefixQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_evcon_source_skip_moving_keyboard_bios_events worldBefore middleWorld SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary
      profiles haltProfile waitProfile compiled predicateSource predicateImplementation pre stub keyboard data entry
      (by unfold AssemblyConcrete.evconStackReserve;omega) (by omega) clauseCell testCell currentCell clausesWord clausesBound platform quiet
  have tailCoverage : tailReserve≤AssemblyConcrete.evconStackReserve predicateReserve tailReserve := by unfold AssemblyConcrete.evconStackReserve;omega
  have tailSame : 15904+tailReserve+(AssemblyConcrete.evconStackReserve predicateReserve tailReserve-tailReserve+spare)=
      15904+AssemblyConcrete.evconStackReserve predicateReserve tailReserve+spare := by omega
  have tailImplementation := tailIH middleWorld worldAfter secondObserved (frontier.mono heap.2.1.1)
    (AssemblyConcrete.evconStackReserve predicateReserve tailReserve-tailReserve+spare)
  rw [tailSame] at tailImplementation
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,tailSource,post,loaded,finalKeyboard⟩ :=
    tailImplementation middle predicateCursor middleCommon middleStub middleData middleKeyboard middleIP (by rw [middleSP];exact upper)
      tailWord tailBound testedInvariant platform {prefixQuiet with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,middleSP];exact prefixWords _ (Nat.le_refl _) pre.room.upper
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (below : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [middleSP];exact above) below).trans (prefixWords offset above below)
  have bios := SectorLisp.X86.bios_execution_append prefixBios tailBios
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans prefixRun tailRun,fullImageGcArchitectureCore_steps_trans prefixCore tailCore,bios,
    AssemblyConcrete.Evcon.skipped clauseCell testCell predicateSource currentCell tailSource,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans prefixQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_selected_frontier_child_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_evcon_skipped_frontier_child_resource_moving_keyboard_bios_goal
