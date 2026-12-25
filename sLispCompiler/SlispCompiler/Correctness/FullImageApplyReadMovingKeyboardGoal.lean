/- Full original READ source discharges the actual moving-cursor Apply child
   contract for EVERY spare reserve and admitted actual machine entry. Complete
   result/data/firmware/caller/quiet and source BIOS observations are retained.
   Only pure whole compiler/source resource invariants are parameters.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplyReadSourceDataFirmwareReturn
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageCompileReaderDataFootprint
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_apply_read_moving_keyboard_goal
    (auxiliary : Bool)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit symbol sourceReserve : Nat} {arguments localEnvironment value : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (compiled : Full.compile text=.ok image)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments
      localEnvironment output value observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (bufferRoom : 32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528)
    (compatibleLimit : limit≤image.layout.symbolLimit)
    (fields : ∀ atom car cdr,input.eval.atomicFields atom=some (car,cdr) → atom+3<input.finish)
    (footprint : FullImageReaderRetainedDataFootprint image input) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output (.atom symbol) arguments localEnvironment value observations sourceReserve input.eval.world output.eval.world := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry ax si functionBound valuesBound upper staticBound invariant platform quiet
  obtain ⟨final,count,events,finalCursor,run,core,bios,returned,finalKeyboard,gc⟩ :=
    fullCompile_apply_read_source_execution_firmware_return auxiliary input.eval.world profiles haltProfile waitProfile
      compiled pre keyboard stub data source kind ax si entry (by omega) bufferRoom rfl compatibleLimit fields platform quiet footprint upper
  exact ⟨final,count,events,finalCursor,run,core,bios,SectorLisp.X86.runtime_apply_resource_budget_semantics source,
    returned,returned.data,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_moving_keyboard_goal
