import SlispCompiler.Correctness.FullImageAssocValueEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual value MOV385 preserve the complete common call representation. -/
theorem fullImage_assoc_value_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageAssocValueArch st) limit reserve environment := by
  have frame : (fullImageAssocValueArch st).memory = st.memory ∧
      (fullImageAssocValueArch st).segments = st.segments ∧
      (fullImageAssocValueArch st).regs .cx = st.regs .cx ∧
      (fullImageAssocValueArch st).regs .bp = st.regs .bp ∧
      (fullImageAssocValueArch st).regs .sp = st.regs .sp ∧
      (fullImageAssocValueArch st).regs .bx = st.regs .bx ∧
      (fullImageAssocValueArch st).regs .dx = st.regs .dx ∧
      (fullImageAssocValueArch st).flags = st.flags := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImageAssocValueArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageAssocValueArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageAssocValueArch st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImageAssocValueArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImageAssocValueArch st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImageAssocValueArch st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageAssocValueArch st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Every caller word survives; there are no RAM writes at value MOV385. -/
theorem fullImage_assoc_value_caller_word (st : State) (offset : Word) :
    loadWord (fullImageAssocValueArch st) .ss offset = loadWord st .ss offset := by
  rfl

end SlispCompiler.Correctness
