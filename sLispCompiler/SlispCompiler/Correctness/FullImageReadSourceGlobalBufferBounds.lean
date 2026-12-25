import SlispCompiler.Correctness.FullImageReadSourceFirstByteFinishBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
/- The existing whole READ buffer interval supplies the exact first-byte
finish guard. No machine outcome is an input. aided by Muse Spark and Codex. -/
theorem fullImage_read_first_byte_global_buffer_bounds
    {input output : RuntimeEvalState} {before : State}
    (monotone : input.eval.data.next≤output.eval.data.next)
    (bufferRoom : 32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528)
    (destination : before.regs .di=encodeCell input.eval.data.next+1)
    (buffer : loadWord before .ds 0xfffe=BitVec.ofNat 16 65528) :
    input.eval.data.next≤8189 ∧ 32768+4*input.eval.data.next≤65528 ∧
      (before.regs .di).toNat=32768+4*input.eval.data.next+1 ∧
      32768+4*input.eval.data.next≤(before.regs .di).toNat ∧
      (before.regs .di).toNat<65532 ∧
      (before.regs .di).toNat≤(loadWord before .ds 0xfffe).toNat ∧
      conditionHolds (nativeGetTokenBufferCompared before).flags .above=false := by
  have capacity : 32768+4*input.eval.data.next≤65528 := by omega
  have bounded : input.eval.data.next≤8189 := by omega
  obtain ⟨numeric,lower,upper,safeIff⟩ := fullImage_read_first_byte_finish_guard_iff capacity destination buffer
  have safe := safeIff.mpr bounded
  exact ⟨bounded,capacity,numeric,lower,upper,safe,nativeGetTokenBuffer_not_above before safe⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_first_byte_global_buffer_bounds
