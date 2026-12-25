/- The original arbitrary finite READ334 child is supplied from padded source
   resources, recursive validity and compiler name frontier. Buffer, atomic
   field and returned data/firmware facts are derived, not success premises.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImagePaddedReadSourceResources
import SlispCompiler.Correctness.FullImageApplyReadMovingKeyboardGoal
import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

theorem fullCompile_apply_padded_read_compiler_source_moving_keyboard_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy}
    {limit symbol sourceReserve : Nat} {input output : AssemblyConcrete.RuntimeEvalState}
    {arguments localEnvironment result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit input (.atom symbol)
      arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (compatibleLimit : limit≤image.layout.symbolLimit)
    (nameFrontier : FullImageCompilerNameFrontier image input) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output (.atom symbol) arguments localEnvironment result observations sourceReserve
      input.eval.world output.eval.world := by
  intro spare before cursor pre stub data keyboard entry ax si functionBound valuesBound upper staticBound invariant platform quiet
  have footprint := fullCompile_reader_source_retained_data_footprint compiled invariant staticBound nameFrontier
  obtain ⟨_,_,_,_,bounds,_⟩ := SectorLisp.X86.runtime_apply_padded_read_leaf source kind
  exact (fullCompile_apply_read_moving_keyboard_goal auxiliary compiled
    (SectorLisp.X86.runtime_apply_padded_resource_budget_erases source) kind bounds.padding compatibleLimit
    invariant.fieldsBefore footprint) spare before cursor pre stub data keyboard entry ax si functionBound valuesBound
    upper staticBound invariant platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_read_compiler_source_moving_keyboard_goal
