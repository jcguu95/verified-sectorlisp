import SlispCompiler.Correctness.FullImageEvconMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual Evcon MOV391 preserve the complete common call representation. -/
theorem fullImage_evcon_mov_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageEvconMovArch st) limit reserve environment := by
  have frame : (fullImageEvconMovArch st).memory = st.memory ∧
      (fullImageEvconMovArch st).segments = st.segments ∧
      (fullImageEvconMovArch st).regs .cx = st.regs .cx ∧
      (fullImageEvconMovArch st).regs .bp = st.regs .bp ∧
      (fullImageEvconMovArch st).regs .sp = st.regs .sp ∧
      (fullImageEvconMovArch st).regs .bx = st.regs .bx ∧
      (fullImageEvconMovArch st).regs .dx = st.regs .dx ∧
      (fullImageEvconMovArch st).flags = st.flags := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImageEvconMovArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageEvconMovArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageEvconMovArch st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImageEvconMovArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImageEvconMovArch st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImageEvconMovArch st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageEvconMovArch st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Every caller word survives; there are no RAM writes at Evcon MOV391. -/
theorem fullImage_evcon_mov_caller_word (st : State) (offset : Word) :
    loadWord (fullImageEvconMovArch st) .ss offset = loadWord st .ss offset := by
  rfl

end SlispCompiler.Correctness
