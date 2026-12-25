import SlispCompiler.Correctness.FullImageAssocMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both actual Assoc MOV sites preserve the complete common call representation. -/
theorem fullImage_assoc_mov_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr} (tail : Bool)
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImageAssocMovArch tail st) limit reserve environment := by
  have frame : (fullImageAssocMovArch tail st).memory = st.memory ∧
      (fullImageAssocMovArch tail st).segments = st.segments ∧
      (fullImageAssocMovArch tail st).regs .cx = st.regs .cx ∧
      (fullImageAssocMovArch tail st).regs .bp = st.regs .bp ∧
      (fullImageAssocMovArch tail st).regs .sp = st.regs .sp ∧
      (fullImageAssocMovArch tail st).regs .bx = st.regs .bx ∧
      (fullImageAssocMovArch tail st).regs .dx = st.regs .dx ∧
      (fullImageAssocMovArch tail st).flags = st.flags := by
    cases tail <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImageAssocMovArch tail st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageAssocMovArch tail st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageAssocMovArch tail st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImageAssocMovArch tail st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImageAssocMovArch tail st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImageAssocMovArch tail st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageAssocMovArch tail st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Every caller word survives; there are no RAM writes at either MOV. -/
theorem fullImage_assoc_mov_caller_word (tail : Bool) (st : State) (offset : Word) :
    loadWord (fullImageAssocMovArch tail st) .ss offset = loadWord st .ss offset := by
  cases tail <;> rfl

/-- Any represented cell supplies the actual environment CAR and CDR words. -/
theorem fullImage_assoc_mov_cell_words {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {localEnvironment binding tail : Ptr} (rep : EvalMemoryRep semantic.eval st)
    (cell : Lisp.fetch semantic.eval.data.heap localEnvironment=some (binding,tail))
    (word : st.regs .si=encodePtr localEnvironment) (bx : st.regs .bx=2) :
    (fullImageAssocMovArch false st).regs .di=encodePtr binding ∧
      (fullImageAssocMovArch true st).regs .si=encodePtr tail := by
  have fields : MachineCell st (encodePtr localEnvironment) (encodePtr binding) (encodePtr tail) := by
    cases localEnvironment with
    | atom symbol => cases cell
    | cell address => exact rep.heap.encoded address binding tail cell
  constructor
  · change read16 st.memory (physical (st.segments .ds) (st.regs .si+0))=_
    rw [word];simpa [loadWord] using fields.1
  · change read16 st.memory (physical (st.segments .ds) (st.regs .bx+st.regs .si+0))=_
    rw [bx,word]
    simpa [BitVec.add_comm,loadWord] using fields.2

end SlispCompiler.Correctness
