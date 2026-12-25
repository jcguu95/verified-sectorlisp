import SlispCompiler.Correctness.FullImageConsPatchResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A genuine read/control frame may change arithmetic flags while retaining
all heap, namespace, spare, code, reserve and environment resources. -/
theorem FullImageCallPre.readonly_register_frame {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (memoryEq : final.memory = before.memory) (segmentsEq : final.segments = before.segments)
    (cxEq : final.regs .cx=before.regs .cx) (bpEq : final.regs .bp=before.regs .bp)
    (spEq : final.regs .sp=before.regs .sp) (bxEq : final.regs .bx=before.regs .bx)
    (dxEq : final.regs .dx=before.regs .dx) (directionEq : final.flags.direction = before.flags.direction) :
    FullImageCallPre image semantic final limit reserve environment := by
  have cx := cxEq
  have bp := bpEq
  have heap : MachineHeap final semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segmentsEq .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields final semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval final :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memoryEq segmentsEq
  have room : RuntimeStackRoom semantic final limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [spEq];exact pre.room.lower
    · rw [spEq];exact pre.room.upper
    · rw [spEq];exact pre.room.spare
    · intro symbol car cdr found;rw [spEq];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image final := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memoryEq];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segmentsEq bxEq
    directionEq dxEq

end SlispCompiler.Correctness
