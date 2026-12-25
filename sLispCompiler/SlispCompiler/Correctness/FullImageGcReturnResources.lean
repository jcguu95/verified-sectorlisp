import SlispCompiler.Correctness.FullImageGcPaddingCollectionFrameEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Under the old collection upper bound, the returned common contract
requires exactly SP+7<32768. This is a resource necessity, not a test trace. -/
theorem fullImage_gc_return_upper_iff {stack : Word}
    (oldUpper : stack.toNat+5<32768) :
    (stack+6).toNat+1<32768 ↔ stack.toNat+7<32768 := by
  have six : (6 : Word).toNat=6 := by decide
  simp only [BitVec.toNat_add,six]
  omega

/-- A concrete arithmetic obstruction to strengthening the old GC post
without strengthening its resources. No reachability claim is made here. -/
theorem fullImage_gc_old_upper_insufficient :
    ∃ stack : Word,stack.toNat+5<32768 ∧ ¬ ((stack+6).toNat+1<32768) := by
  exact ⟨32762,by decide,by decide⟩

/-- Restoring six consumed bytes retains the requested reserve. The stronger
nonwrapping upper bound is explicit; the old GC SP+5 bound is insufficient
for the returned common contract's SP+1 condition. -/
theorem fullImage_gc_return_stack_room
    {semantic : AssemblyConcrete.RuntimeEvalState} {before final : SectorLisp.X86.State}
    {heap : Heap} {next limit reserve : Nat}
    (room : SectorLisp.X86.RuntimeStackRoom semantic before limit reserve)
    (stack : final.regs .sp=before.regs .sp+6)
    (upper : (before.regs .sp).toNat+7<32768) :
    SectorLisp.X86.RuntimeStackRoom (AssemblyConcrete.runtimeCollect semantic heap next) final limit reserve := by
  have six : (6 : Word).toNat=6 := by decide
  have number : (final.regs .sp).toNat=(before.regs .sp).toNat+6 := by
    rw [stack]
    simp only [BitVec.toNat_add,six]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [number];have lower := room.lower;omega
  · rw [number];omega
  · rw [number];have spare := room.spare;omega
  · intro symbol car cdr found
    change semantic.eval.atomicFields symbol=some (car,cdr) at found
    have atomic := room.atomic symbol car cdr found
    rw [number];omega

/-- GC continuation, actual restored DX and bounded source heap provide the
same endpoint's common full-image contract. No original-CS runtime contract
or separate successful history is used. -/
theorem fullImage_gc_return_common
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : SectorLisp.X86.State} {heap : Heap} {next limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageGcPaddingPre image semantic before limit reserve)
    (representation : SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic heap next) final limit)
    (native : CodeBytesLoaded image final) (runtime : RuntimePatchesLoaded image final)
    (patched : PatchedRuntimeCodeLoaded image final)
    (continuation : FullImageGcCallerContinuationFrame before final)
    (stack : final.regs .sp=before.regs .sp+6) (upper : (before.regs .sp).toNat+7<32768)
    (environmentWord : final.regs .dx=SectorLisp.X86.encodePtr localEnvironment)
    (environmentBound : SectorLisp.X86.PtrInHeap next localEnvironment) :
    FullImageCallPre image (AssemblyConcrete.runtimeCollect semantic heap next) final limit reserve localEnvironment :=
  ⟨representation,fullImage_gc_return_stack_room pre.room stack upper,native,runtime,patched,
    (congrFun continuation.segments .cs).trans pre.codeSegment,
    (congrFun continuation.segments .ds).trans pre.dataSegment,
    (congrFun continuation.segments .ss).trans pre.stackSegment,
    (congrFun continuation.segments .es).trans pre.extraSegment,
    continuation.bx.trans pre.bx,continuation.direction.trans pre.direction,environmentWord,environmentBound⟩

end SlispCompiler.Correctness
