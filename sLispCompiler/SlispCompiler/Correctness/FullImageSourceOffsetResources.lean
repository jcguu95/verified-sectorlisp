import SlispCompiler.Correctness.FullImageSourceReturnResources

/- Restore the parent's reserve at the actual minus-two source-return offset.
No unchanged heap or empty observations are required. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem FullImageCallPre.atomic_same_sp
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageCallPre image output final limit reserve localEnvironment := by
  refine {returned with room:=⟨?_,?_,?_,?_⟩}
  · rw [stack];exact pre.room.lower
  · rw [stack];exact pre.room.upper
  · rw [stack];exact pre.room.spare
  · intro symbol car cdr found
    rw [fields] at found
    rw [stack];exact pre.room.atomic symbol car cdr found

theorem FullImageCallPre.atomic_decrement_two
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve targetReserve childReserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp-2) (covered : 2+targetReserve≤reserve)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageCallPre image output final limit targetReserve localEnvironment := by
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [stack];exact word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  refine {returned with room:=⟨?_,returned.room.upper,?_,?_⟩}
  · rw [number];have := pre.room.lower;omega
  · rw [number];have := pre.room.spare;have := pre.room.lower;omega
  · intro symbol car cdr found
    rw [fields] at found
    have atomic := pre.room.atomic symbol car cdr found
    rw [number];have := pre.room.lower;omega

theorem FullImageCallPre.source_eval_decrement_two
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve targetReserve childReserve : Nat} {expression localEnvironment result : Ptr}
    {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Eval reader printer input expression localEnvironment output result observations)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp-2) (covered : 2+targetReserve≤reserve) :
    FullImageCallPre image output final limit targetReserve localEnvironment :=
  pre.atomic_decrement_two returned stack covered (AssemblyConcrete.eval_atomic_fields source)

theorem FullImageCallPre.atomic_decrement_six
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : State}
    {limit reserve targetReserve childReserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp-6) (covered : 6+targetReserve≤reserve)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageCallPre image output final limit targetReserve localEnvironment := by
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [stack];exact word_decrement_toNat _ 6 (by have := pre.room.lower;omega)
  refine {returned with room:=⟨?_,returned.room.upper,?_,?_⟩}
  · rw [number];have := pre.room.lower;omega
  · rw [number];have := pre.room.spare;have := pre.room.lower;omega
  · intro symbol car cdr found
    rw [fields] at found
    have atomic := pre.room.atomic symbol car cdr found
    rw [number];have := pre.room.lower;omega

end SlispCompiler.Correctness
