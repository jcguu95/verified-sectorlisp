import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageApplyPrintSourceResourceKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The complete original finite PRINT object/list induction, including arbitrary
names, proper/cons/dotted lists and empty NIL-marker CR/LF, supplies the padded
source Apply branch at the actual source worlds. Original caller/resources,
result, firmware and complete keyboard environment are retained. No machine
history or child implementation is supplied. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_padded_print_compiler_source_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.print) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve semantic.eval.world output.eval.world := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have observed := fullImage_padded_apply_source_world_observed source
  obtain ⟨extended,final,count,events,run,core,bios,meaning,returned,loaded,finalKeyboard⟩ :=
    fullCompile_apply_print_source_resource_keyboard_bios_goal auxiliary compiled originalSource kind semantic.eval.world output.eval.world observed
      spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  exact ⟨final,count,events,keyboardCursor,run,core,bios,meaning,
    FullImageApplySourceExecutionFirmwareReturn.of_call returned.resultWord returned.resultBound returned.returnIP returned.returnSP returned.common loaded returned.callerWords returned.quiet returned.firmware,
    loaded,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_print_compiler_source_moving_keyboard_bios_goal
