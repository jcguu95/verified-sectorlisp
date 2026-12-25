import SlispCompiler.Correctness.FullImageReturnResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual RET releases two bytes; the same semantic field map recovers those
bytes of reserve as well as its original source/code resources. -/
theorem FullImageCallPre.return_control_restore {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (memoryEq : final.memory=before.memory) (segmentsEq : final.segments=before.segments)
    (registersEq : final.regs=(setReg before .sp (before.regs .sp+2)).regs)
    (upper : (before.regs .sp).toNat+3<32768) (directionEq : final.flags.direction=before.flags.direction) :
    FullImageCallPre image semantic final limit (reserve+2) environment := by
  have common := pre.return_control memoryEq segmentsEq registersEq upper directionEq
  have two : (2 : Word).toNat=2 := by decide
  have sp : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [registersEq];change (before.regs .sp+2).toNat=_
    simp only [BitVec.toNat_add,two];omega
  have room : RuntimeStackRoom semantic final limit (reserve+2) := by
    refine ⟨?_,common.room.upper,?_,?_⟩
    · rw [sp];have := pre.room.lower;omega
    · rw [sp];have := pre.room.spare;omega
    · intro symbol car cdr found;rw [sp];have := pre.room.atomic symbol car cdr found;omega
  exact ⟨common.representation,room,common.nativeCode,common.runtimeWrites,common.patchedRuntime,
    common.codeSegment,common.dataSegment,common.stackSegment,common.extraSegment,common.bx,common.direction,
    common.environmentWord,common.environmentBound⟩

end SlispCompiler.Correctness
