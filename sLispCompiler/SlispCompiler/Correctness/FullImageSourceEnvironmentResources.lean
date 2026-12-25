import SlispCompiler.Correctness.FullImageSourceOffsetResources
import SectorLisp.X86.RuntimeResourceBudget

/- Restore parent room across a source environment change. Actual stack offsets
and atomic-field preservation suffice; the returned representation remains intact.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem FullImageCallPre.atomic_same_sp_environment
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve childReserve : Nat} {localEnvironment extended : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageCallPre image output final limit childReserve extended)
    (stack : final.regs .sp=before.regs .sp)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageCallPre image output final limit reserve extended := by
  refine {returned with room:=⟨?_,?_,?_,?_⟩}
  · rw [stack];exact pre.room.lower
  · rw [stack];exact pre.room.upper
  · rw [stack];exact pre.room.spare
  · intro symbol car cdr found
    rw [fields] at found
    rw [stack];exact pre.room.atomic symbol car cdr found

theorem FullImageCallPre.atomic_decrement_four_environment
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve targetReserve childReserve : Nat} {localEnvironment extended : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageCallPre image output final limit childReserve extended)
    (stack : final.regs .sp=before.regs .sp-4) (covered : 4+targetReserve≤reserve)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageCallPre image output final limit targetReserve extended := by
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [stack];exact word_decrement_toNat _ 4 (by have := pre.room.lower;omega)
  refine {returned with room:=⟨?_,returned.room.upper,?_,?_⟩}
  · rw [number];have := pre.room.lower;omega
  · rw [number];have := pre.room.spare;have := pre.room.lower;omega
  · intro symbol car cdr found
    rw [fields] at found
    have atomic := pre.room.atomic symbol car cdr found
    rw [number];have := pre.room.lower;omega

theorem fullImage_evlis_resource_output_capacity
    {policy : AssemblyConcrete.StackPolicy} {limit reserve : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List BiosEvent}
    (source : RuntimeEvlisResourceBudget policy limit input items localEnvironment output result observations reserve)
    (capacity : input.eval.data.next<8192) : output.eval.data.next<8192 := by
  cases source with
  | nil => exact capacity
  | cons nonNil cell head tail room => exact room

end SlispCompiler.Correctness
