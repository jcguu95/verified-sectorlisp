import SlispCompiler.Correctness.FullImageConsReturnedResources
import SlispCompiler.Correctness.FullImageReturnedExecutionResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual Cons terminal resources allow original caller32766 and final32768.
No extra caller word is required after real RET. Source allocation resources
without an unrelated local-environment DX.
   This resource adapter makes no execution claim on its own.
   Aided by Muse Spark and Codex. -/
/-- The genuine native return state satisfies the updated reader execution
contract, preserving the independent pending DX role for source runtimeAlloc. No legacy code view is substituted. -/
theorem fullImage_reader_cons_terminal_resources {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat} {p q : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (capacity : semantic.eval.data.next+1<8192)
    (car : before.regs .di=encodePtr p) (cdr : before.regs .ax=encodePtr q)
    (hp : PtrInHeap semantic.eval.data.next p) (hq : PtrInHeap semantic.eval.data.next q)
    (memory : out.memory=(cons6 before).memory) (regs : out.regs=(cons6 before).regs)
    (segments : out.segments=before.segments) (direction : out.flags.direction=before.flags.direction)
    (runtime : RuntimePatchesLoaded image out) (native : CodeBytesLoaded image out) :
    FullImageReturnedExecutionPre image (runtimeAlloc semantic p q) out limit (reserve+2) := by
  have upper := pre.room.upper
  have canonical := fullImageCons_runtimeSpare pre.representation pre.bx capacity car cdr hp hq
  have representation := fullImageRuntimeSpare_frame canonical memory regs segments
  have sp : (out.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [regs,cons6_regs]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have room : FullImageReturnedStackRoom (runtimeAlloc semantic p q) out limit (reserve+2) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have lower := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have spare := pre.room.spare;omega
    · intro symbol a b found
      have old := pre.room.atomic symbol a b found
      rw [sp];omega
  have bx : out.regs .bx=before.regs .bx := by rw [regs,cons6_regs]
  exact ⟨representation,room,native,runtime,patchedRuntimeCodeLoaded_of_shape (fullCompile_runtimeShape compiled) runtime,
    (congrFun segments .cs).trans pre.codeSegment,(congrFun segments .ds).trans pre.dataSegment,
    (congrFun segments .ss).trans pre.stackSegment,(congrFun segments .es).trans pre.extraSegment,
    bx.trans pre.bx,direction.trans pre.direction⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_reader_cons_terminal_resources
