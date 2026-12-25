import SlispCompiler.Correctness.FullImageInternSearchResources
import SlispCompiler.Correctness.FullImageExecutionReturnResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 1000000
/- Restored actual CX recovers full heap resources; aided by Muse Spark and Codex. -/
/-- Restoring the saved frontier and consuming saved CX
recovers full resources on the actual machine and releases two stack bytes.
The frame must be supplied by actual POP CX, not a proposed execution result. -/
theorem FullImageInternSearchResources.pop_frontier_frame {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {frontier : Word} {limit reserve : Nat}
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments)
    (cx : out.regs .cx=frontier) (bp : out.regs .bp=before.regs .bp)
    (bx : out.regs .bx=before.regs .bx) (stack : out.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768)
    (direction : out.flags.direction=before.flags.direction) :
    FullImageExecutionPre image semantic out limit (reserve+2) := by
  have sp : (out.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.projection.representation.runtime.evaluation.heap.ds,
      pre.projection.representation.runtime.evaluation.heap.capacity,
      cx.trans pre.projection.representation.runtime.evaluation.heap.frontier,
      pre.projection.representation.runtime.evaluation.heap.domain,
      pre.projection.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments,setReg] using
      pre.projection.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments,setReg] using
      pre.projection.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval out :=
    ⟨heap,atomic,bp.trans pre.projection.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.projection.representation evaluation memory segments
  have originalRoom : RuntimeStackRoom semantic before limit reserve :=
    ⟨pre.projection.room.lower,pre.projection.room.upper,pre.projection.room.spare,pre.projection.room.atomic⟩
  have room : RuntimeStackRoom semantic out limit (reserve+2) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have := originalRoom.lower;omega
    · rw [sp];omega
    · rw [sp];have := originalRoom.spare;omega
    · intro symbol car cdr found;rw [sp];have := originalRoom.atomic symbol car cdr found;omega
  have native : CodeBytesLoaded image out := by
    intro i byte member;rw [memory];exact pre.projection.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image out := by
    intro i byte member;rw [memory];exact pre.projection.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes,members,loaded⟩ := pre.projection.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageExecutionPre_control_frame pre.projection representation room native runtime patched
    segments bx direction
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageInternSearchResources.pop_frontier_frame
