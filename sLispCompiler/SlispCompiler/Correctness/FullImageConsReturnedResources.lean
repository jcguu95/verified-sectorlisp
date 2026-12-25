import SlispCompiler.Correctness.FullImageConsRuntimeRepresentation
import SlispCompiler.Correctness.FullImageNativeCons7Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Equality of actual RAM/registers/segments transports the entire source,
symbol and spare representation; instruction pointer and arithmetic flags are
procedure-specific and need not coincide with the canonical allocation. -/
theorem fullImageRuntimeSpare_frame {semantic : RuntimeEvalState} {before out : State} {limit : Nat}
    (rep : RuntimeSpareRep semantic before limit) (memory : out.memory=before.memory)
    (regs : out.regs=before.regs) (segments : out.segments=before.segments) :
    RuntimeSpareRep semantic out limit := by
  have old := rep.runtime.evaluation
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans old.heap.ds,old.heap.capacity,(congrFun regs .cx).trans old.heap.frontier,old.heap.domain,old.heap.children,?_⟩
    intro a p q found
    simpa only [MachineCell,loadWord,memory,segments] using old.heap.encoded a p q found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next := by
    intro symbol p q found
    simpa only [MachineCell,loadWord,memory,segments] using old.atomic symbol p q found
  exact runtime_spare_readonly_rep rep ⟨heap,atomic,(congrFun regs .bp).trans old.cache⟩ memory segments

/-- The genuine native return state satisfies the updated common call
contract for source runtimeAlloc. No legacy code view is substituted. -/
theorem fullImageCons_returned_common {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat} {localEnvironment p q : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before limit reserve localEnvironment)
    (capacity : semantic.eval.data.next+1<8192)
    (car : before.regs .di=encodePtr p) (cdr : before.regs .ax=encodePtr q)
    (hp : PtrInHeap semantic.eval.data.next p) (hq : PtrInHeap semantic.eval.data.next q)
    (upper : (before.regs .sp).toNat+3<32768)
    (memory : out.memory=(cons6 before).memory) (regs : out.regs=(cons6 before).regs)
    (segments : out.segments=before.segments) (direction : out.flags.direction=before.flags.direction)
    (runtime : RuntimePatchesLoaded image out) (native : CodeBytesLoaded image out) :
    FullImageCallPre image (runtimeAlloc semantic p q) out limit reserve localEnvironment := by
  have canonical := fullImageCons_runtimeSpare pre.representation pre.bx capacity car cdr hp hq
  have representation := fullImageRuntimeSpare_frame canonical memory regs segments
  have sp : (out.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [regs,cons6_regs]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have room : RuntimeStackRoom (runtimeAlloc semantic p q) out limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have lower := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have spare := pre.room.spare;omega
    · intro symbol a b found
      have old := pre.room.atomic symbol a b found
      rw [sp];omega
  have bx : out.regs .bx=before.regs .bx := by rw [regs,cons6_regs]
  have dx : out.regs .dx=before.regs .dx := by rw [regs,cons6_regs]
  exact ⟨representation,room,native,runtime,patchedRuntimeCodeLoaded_of_shape (fullCompile_runtimeShape compiled) runtime,
    (congrFun segments .cs).trans pre.codeSegment,(congrFun segments .ds).trans pre.dataSegment,
    (congrFun segments .ss).trans pre.stackSegment,(congrFun segments .es).trans pre.extraSegment,
    bx.trans pre.bx,direction.trans pre.direction,dx.trans pre.environmentWord,
    ptrInHeap_mono (show semantic.eval.data.next ≤ (runtimeAlloc semantic p q).eval.data.next by change semantic.eval.data.next≤semantic.eval.data.next+1;omega) pre.environmentBound⟩

end SlispCompiler.Correctness
