import SlispCompiler.Correctness.FullImageConsReturnedResources
import SlispCompiler.Correctness.FullImageFreshPopDiEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- General readonly argument frame with separately derived stack room. -/
theorem FullImageCallPre.argument_room_frame {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before out : State} {limit reserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve oldEnvironment)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments)
    (cx : out.regs .cx=before.regs .cx) (bp : out.regs .bp=before.regs .bp)
    (bx : out.regs .bx=before.regs .bx)
    (direction : out.flags.direction=before.flags.direction)
    (dx : out.regs .dx=encodePtr newEnvironment) (bound : PtrInHeap semantic.eval.data.next newEnvironment)
    (room : RuntimeStackRoom semantic out limit reserve) :
    FullImageCallPre image semantic out limit reserve newEnvironment := by
  have old := pre.representation.runtime.evaluation
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans old.heap.ds,old.heap.capacity,cx.trans old.heap.frontier,old.heap.domain,old.heap.children,?_⟩
    intro a p q found
    simpa only [MachineCell,loadWord,memory,segments] using old.heap.encoded a p q found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next := by
    intro symbol p q found
    simpa only [MachineCell,loadWord,memory,segments] using old.atomic symbol p q found
  have representation := runtime_spare_readonly_rep pre.representation ⟨heap,atomic,bp.trans old.cache⟩ memory segments
  have native : CodeBytesLoaded image out := by intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image out := by intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact ⟨representation,room,native,runtime,patched,(congrFun segments .cs).trans pre.codeSegment,
    (congrFun segments .ds).trans pre.dataSegment,(congrFun segments .ss).trans pre.stackSegment,
    (congrFun segments .es).trans pre.extraSegment,bx.trans pre.bx,direction.trans pre.direction,dx,bound⟩

/-- Actual POP DI changes only its destination and SP; source/cache/spare and
all compiler byte views survive the real stack read. -/
theorem fullImage_pairlis_pop_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (fullImageFreshPopDiArch st) limit reserve localEnvironment := by
  have sp : ((fullImageFreshPopDiArch st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    change (st.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have room : RuntimeStackRoom semantic (fullImageFreshPopDiArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have := pre.room.spare;omega
    · intro symbol p q found;rw [sp];have := pre.room.atomic symbol p q found;omega
  exact pre.argument_room_frame rfl rfl rfl rfl rfl rfl pre.environmentWord pre.environmentBound room

end SlispCompiler.Correctness
