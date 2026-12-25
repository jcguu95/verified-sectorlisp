import SlispCompiler.Correctness.FullImageExecutionReturnReserveResources

/- Recover the caller reserve from actual common resources and returned SP.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem FullImageExecutionPre.restore_returned_reserve {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve currentReserve : Nat}
    (common : FullImageExecutionPre image semantic final limit currentReserve)
    (original : RuntimeStackRoom semantic before limit reserve)
    (stack : final.regs .sp=before.regs .sp+2) : FullImageExecutionPre image semantic final limit (reserve+2) := by
  have two : (2 : Word).toNat=2 := by decide
  have sp : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [stack];simp only [BitVec.toNat_add,two];have := original.upper;omega
  have room : RuntimeStackRoom semantic final limit (reserve+2) := by
    refine ⟨?_,common.room.upper,?_,?_⟩
    · rw [sp];have := original.lower;omega
    · rw [sp];have := original.spare;omega
    · intro symbol car cdr found;rw [sp];have := original.atomic symbol car cdr found;omega
  exact ⟨common.representation,room,common.nativeCode,common.runtimeWrites,common.patchedRuntime,
    common.codeSegment,common.dataSegment,common.stackSegment,common.extraSegment,common.bx,common.direction⟩
end SlispCompiler.Correctness
