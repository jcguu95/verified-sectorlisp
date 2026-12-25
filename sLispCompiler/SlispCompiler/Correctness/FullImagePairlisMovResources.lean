import SlispCompiler.Correctness.FullImagePairlisMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Both real MOV sites preserve the complete common call representation. -/
theorem fullImage_pairlis_mov_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr} (arguments : Bool)
    (pre : FullImageCallPre image semantic st limit reserve environment) :
    FullImageCallPre image semantic (fullImagePairlisMovArch arguments st) limit reserve environment := by
  have frame : (fullImagePairlisMovArch arguments st).memory = st.memory ∧
      (fullImagePairlisMovArch arguments st).segments = st.segments ∧
      (fullImagePairlisMovArch arguments st).regs .cx = st.regs .cx ∧
      (fullImagePairlisMovArch arguments st).regs .bp = st.regs .bp ∧
      (fullImagePairlisMovArch arguments st).regs .sp = st.regs .sp ∧
      (fullImagePairlisMovArch arguments st).regs .bx = st.regs .bx ∧
      (fullImagePairlisMovArch arguments st).regs .dx = st.regs .dx ∧
      (fullImagePairlisMovArch arguments st).flags = st.flags := by
    cases arguments <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨memory,segments,cx,bp,sp,bx,dx,flags⟩ := frame
  have heap : MachineHeap (fullImagePairlisMovArch arguments st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImagePairlisMovArch arguments st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImagePairlisMovArch arguments st) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memory segments
  have room : RuntimeStackRoom semantic (fullImagePairlisMovArch arguments st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image (fullImagePairlisMovArch arguments st) := by
    intro i byte member;rw [memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image (fullImagePairlisMovArch arguments st) := by
    intro i byte member;rw [memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImagePairlisMovArch arguments st) := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Every caller word survives; there are no RAM writes at either MOV. -/
theorem fullImage_pairlis_mov_caller_word (arguments : Bool) (st : State) (offset : Word) :
    loadWord (fullImagePairlisMovArch arguments st) .ss offset = loadWord st .ss offset := by
  cases arguments <;> rfl

/-- MOV351 reads the represented parameter CAR from its original DS address. -/
theorem fullImage_pairlis_mov_parameter_value {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {parameters p ps : Ptr} (rep : EvalMemoryRep semantic.eval st)
    (cell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (word : st.regs .di = encodePtr parameters) :
    (fullImagePairlisMovArch false st).regs .di = encodePtr p := by
  have fields : MachineCell st (encodePtr parameters) (encodePtr p) (encodePtr ps) := by
    cases parameters with
    | atom symbol => cases cell
    | cell address => exact rep.heap.encoded address p ps cell
  change read16 st.memory (physical (st.segments .ds) (st.regs .di+0)) = _
  rw [word];simpa [loadWord] using fields.1

/-- MOV353 reads the represented argument CDR, after the genuine LODSW. -/
theorem fullImage_pairlis_mov_argument_value {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {arguments q qs : Ptr} (rep : EvalMemoryRep semantic.eval st)
    (cell : Lisp.fetch semantic.eval.data.heap arguments = some (q,qs))
    (word : st.regs .si = encodePtr arguments+2) :
    (fullImagePairlisMovArch true st).regs .si = encodePtr qs := by
  have fields : MachineCell st (encodePtr arguments) (encodePtr q) (encodePtr qs) := by
    cases arguments with
    | atom symbol => cases cell
    | cell address => exact rep.heap.encoded address q qs cell
  change read16 st.memory (physical (st.segments .ds) (st.regs .si+0)) = _
  rw [word];simpa [loadWord] using fields.2

end SlispCompiler.Correctness
