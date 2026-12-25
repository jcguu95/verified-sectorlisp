import SlispCompiler.Correctness.FullImageCallPre
import SectorLisp.AssemblyConcreteAtomicFrame

/- Source Eval transports its atomic map. An actual RET restores the parent's
reserve even after allocation, GC, READ or PRINT. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem fullImage_runtime_stack_room_return {input output : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat}
    (room : RuntimeStackRoom input before limit reserve)
    (stack : final.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768)
    (fields : output.eval.atomicFields=input.eval.atomicFields) : RuntimeStackRoom output final limit reserve := by
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [number];have := room.lower;omega
  · rw [number];omega
  · rw [number];have := room.spare;omega
  · intro symbol car cdr defined
    rw [fields] at defined
    have atomic := room.atomic symbol car cdr defined
    rw [number];omega

theorem FullImageCallPre.source_eval_return
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State} {limit reserve childReserve : Nat}
    {expression localEnvironment result : Ptr} {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Eval reader printer input expression localEnvironment output result observations)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768) : FullImageCallPre image output final limit reserve localEnvironment := by
  exact {returned with room:=fullImage_runtime_stack_room_return pre.room stack upper (AssemblyConcrete.eval_atomic_fields source)}

/-- All source Evlis effects preserve the atomic map; an actual RET restores
its caller's original reserve. No empty-observation or unchanged-heap premise. -/
theorem FullImageCallPre.source_evlis_return
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State} {limit reserve childReserve : Nat}
    {items localEnvironment result : Ptr} {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Evlis reader printer input items localEnvironment output result observations)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768) : FullImageCallPre image output final limit reserve localEnvironment := by
  exact {returned with room:=fullImage_runtime_stack_room_return pre.room stack upper (AssemblyConcrete.evlis_atomic_fields source)}

theorem FullImageCallPre.source_evcon_return
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State} {limit reserve childReserve : Nat}
    {items localEnvironment result : Ptr} {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Evcon reader printer input items localEnvironment output result observations)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768) : FullImageCallPre image output final limit reserve localEnvironment := by
  exact {returned with room:=fullImage_runtime_stack_room_return pre.room stack upper (AssemblyConcrete.evcon_atomic_fields source)}

/-- A source predicate and actual unchanged SP restore the parent reserve
when Evcon skips a clause; changing heap and observations remain unrestricted. -/
theorem FullImageCallPre.source_eval_same_sp
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State} {limit reserve childReserve : Nat}
    {expression localEnvironment result : Ptr} {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Eval reader printer input expression localEnvironment output result observations)
    (returned : FullImageCallPre image output final limit childReserve localEnvironment)
    (stack : final.regs .sp=before.regs .sp) : FullImageCallPre image output final limit reserve localEnvironment := by
  have fields := AssemblyConcrete.eval_atomic_fields source
  refine {returned with room:=⟨?_,?_,?_,?_⟩}
  · rw [stack];exact pre.room.lower
  · rw [stack];exact pre.room.upper
  · rw [stack];exact pre.room.spare
  · intro symbol car cdr found
    rw [fields] at found
    rw [stack];exact pre.room.atomic symbol car cdr found

end SlispCompiler.Correctness
