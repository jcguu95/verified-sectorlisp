import SlispCompiler.Correctness.FullImageAssocScasEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual SCASW380 preserves the complete common call representation. -/
theorem fullImage_assoc_scas_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageAssocScasArch st) limit reserve environment := by
  have frame : (fullImageAssocScasArch st).memory = st.memory ∧
      (fullImageAssocScasArch st).segments = st.segments ∧
      (fullImageAssocScasArch st).regs .cx = st.regs .cx ∧
      (fullImageAssocScasArch st).regs .bp = st.regs .bp ∧
      (fullImageAssocScasArch st).regs .sp = st.regs .sp ∧
      (fullImageAssocScasArch st).regs .bx = st.regs .bx ∧
      (fullImageAssocScasArch st).regs .dx = st.regs .dx ∧
      (fullImageAssocScasArch st).flags.direction = st.flags.direction := by
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImageAssocScasArch st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageAssocScasArch st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageAssocScasArch st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImageAssocScasArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImageAssocScasArch st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImageAssocScasArch st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageAssocScasArch st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    flags dx

/-- Every caller word survives; there are no RAM writes at SCASW380. -/
theorem fullImage_assoc_scas_caller_word (st : State) (offset : Word) :
    loadWord (fullImageAssocScasArch st) .ss offset = loadWord st .ss offset := by
  rfl

end SlispCompiler.Correctness
