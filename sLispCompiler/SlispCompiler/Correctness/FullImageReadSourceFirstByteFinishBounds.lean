import SlispCompiler.Correctness.FullImageApplyReadSourceLookParenControl
import SlispCompiler.Correctness.FullImageGetTokenBufferGuard
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Exact first-byte endpoint bounds for the actual label22 guard.
The arithmetic edge is not claimed to inhabit every full READ source premise.
aided by Muse Spark and Codex. -/
theorem fullImage_read_first_byte_finish_guard_iff
    {semantic : RuntimeEvalState} {before : State}
    (capacity : 32768+4*semantic.eval.data.next≤65528)
    (destination : before.regs .di=encodeCell semantic.eval.data.next+1)
    (buffer : loadWord before .ds 0xfffe=BitVec.ofNat 16 65528) :
    (before.regs .di).toNat=32768+4*semantic.eval.data.next+1 ∧
      32768+4*semantic.eval.data.next≤(before.regs .di).toNat ∧
      (before.regs .di).toNat<65532 ∧
      ((before.regs .di).toNat≤(loadWord before .ds 0xfffe).toNat ↔ semantic.eval.data.next≤8189) := by
  have bounded : 32768+4*semantic.eval.data.next+1<65536 := by omega
  have address : before.regs .di=BitVec.ofNat 16 (32768+4*semantic.eval.data.next+1) := by
    rw [destination,encodeCell]
    exact BitVec.ofNat_add_ofNat (32768+4*semantic.eval.data.next) 1
  have numeric : (before.regs .di).toNat=32768+4*semantic.eval.data.next+1 := by
    rw [address,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded]
  refine ⟨numeric,by omega,by omega,?_⟩
  rw [numeric,buffer]
  change 32768+4*semantic.eval.data.next+1≤65528 ↔ semantic.eval.data.next≤8189
  omega

/-- The existing first-byte capacity inequality alone admits next8190.
At its exact DI endpoint the actual unsigned label22 comparison selects
the error arm. This does not assert that all complete source guards allow it. -/
theorem fullImage_read_first_byte_capacity_edge
    {semantic : RuntimeEvalState} {before : State}
    (edge : semantic.eval.data.next=8190)
    (destination : before.regs .di=encodeCell semantic.eval.data.next+1)
    (buffer : loadWord before .ds 0xfffe=BitVec.ofNat 16 65528) :
    32768+4*semantic.eval.data.next≤65528 ∧ (before.regs .di).toNat=65529 ∧
      ¬(before.regs .di).toNat≤(loadWord before .ds 0xfffe).toNat ∧
      conditionHolds (nativeGetTokenBufferCompared before).flags .above=true := by
  have actual : before.regs .di=BitVec.ofNat 16 65529 := by
    rw [destination,edge,encodeCell]
    decide
  have carry : (nativeGetTokenBufferCompared before).flags.carry=
      decide ((before.regs .di).toNat<(loadWord before .ds 0xfffe).toNat) := rfl
  have zero : (nativeGetTokenBufferCompared before).flags.zero=(before.regs .di-loadWord before .ds 0xfffe==0) := rfl
  have carryChosen : (nativeGetTokenBufferCompared before).flags.carry=false := by rw [carry,actual,buffer];rfl
  have zeroChosen : (nativeGetTokenBufferCompared before).flags.zero=false := by rw [zero,actual,buffer];rfl
  exact ⟨by rw [edge];decide,by rw [actual];rfl,by rw [actual,buffer];decide,
    by rw [conditionHolds,carryChosen,zeroChosen];rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_first_byte_finish_guard_iff
#print axioms SlispCompiler.Correctness.fullImage_read_first_byte_capacity_edge
