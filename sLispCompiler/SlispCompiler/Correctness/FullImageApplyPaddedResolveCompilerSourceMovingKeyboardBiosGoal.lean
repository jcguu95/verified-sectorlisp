import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
import SlispCompiler.Correctness.FullImageApplyResolveSourceEntryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SectorLisp.X86.RuntimeResourceBudget
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Original resolve source constructor uses exactly its matching Apply child.
The source state, argument word and caller SP are unchanged by actual lookup;
the original max16 child budget is retained. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_padded_resolve_compiler_source_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit childReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {function arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment function)
    (childSource : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic function arguments localEnvironment output result observations childReserve)
    (compilerNames : FullImageCompilerNameFrontier image semantic)
    (childGoal : FullImageCompilerNameFrontier image semantic →
      SectorLisp.X86.observeBiosEvents semantic.eval.world observations=some output.eval.world →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        function arguments localEnvironment result observations childReserve semantic.eval.world output.eval.world) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations (max 16 childReserve) semantic.eval.world output.eval.world := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have observed := fullImage_padded_apply_source_world_observed childSource
  obtain ⟨resolved,misses,prefixEvents,prefixRun,prefixCore,prefixBios,resolvedIP,resolvedFunction,resolvedBound,resolvedSI,resolvedSP,resolvedCommon,resolvedData,resolvedStub,resolvedWords,resolvedQuiet,resolvedKeyboard⟩ :=
    fullCompile_apply_resolve_source_entry_keyboard_bios_events auxiliary semantic.eval.world profiles haltProfile waitProfile compiled kind lookup pre data stub keyboard
      (by omega) (by omega) entry functionBound operatorWord upper platform quiet
  have total : 15904+childReserve+(max 16 childReserve-childReserve+spareReserve)=15904+max 16 childReserve+spareReserve := by
    have := Nat.le_max_right 16 childReserve;omega
  have childPre : FullImageCallPre image semantic resolved.bus.machine.arch limit
      (15904+childReserve+(max 16 childReserve-childReserve+spareReserve)) localEnvironment := by rw [total];exact resolvedCommon
  have childUpper : (resolved.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [resolvedSP];exact upper
  obtain ⟨final,count,events,finalCursor,run,core,bios,meaning,returned,loaded,finalKeyboard⟩ :=
    childGoal compilerNames observed (max 16 childReserve-childReserve+spareReserve) resolved keyboardCursor childPre resolvedStub resolvedData resolvedKeyboard resolvedIP
      resolvedFunction (resolvedSI.trans argumentWord) resolvedBound argumentsBound childUpper staticBound invariant platform {resolvedQuiet with inputs:=rfl}
  have originalSource : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations (max 16 childReserve) :=
    .resolve kind lookup childSource
  have sourceMeaning := SectorLisp.X86.runtime_apply_resource_budget_semantics (SectorLisp.X86.runtime_apply_padded_resource_budget_erases originalSource)
  have originalWord : SectorLisp.X86.loadWord resolved.bus.machine.arch .ss (resolved.bus.machine.arch.regs .sp)=
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [resolvedSP];exact resolvedWords _ (Nat.le_refl _) (by omega)
  have common : FullImageExecutionPre image output final.bus.machine.arch limit
      (15904+max 16 childReserve+spareReserve) := by rw [total] at returned;exact returned.common
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := returned.returnIP.trans originalWord
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [returned.returnSP,resolvedSP]
  have ready := resolvedQuiet.toNativeReady.trans returned.quiet.toNativeReady
  have resumed := ready.fresh returned.quiet.queue returned.quiet.cursor
  refine ⟨final,_,_,finalCursor,RunControl.steps_trans prefixRun run,fullImageGcArchitectureCore_steps_trans prefixCore core,
    SectorLisp.X86.bios_execution_append prefixBios bios,sourceMeaning,
    ⟨returned.resultWord,returned.resultBound,returnIP,returnSP,common,loaded,?_,resumed,returned.firmware⟩,loaded,finalKeyboard⟩
  intro offset above bounded
  exact (returned.callerWords offset (by rw [resolvedSP];exact above) bounded).trans (resolvedWords offset above bounded)
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_resolve_compiler_source_moving_keyboard_bios_goal
