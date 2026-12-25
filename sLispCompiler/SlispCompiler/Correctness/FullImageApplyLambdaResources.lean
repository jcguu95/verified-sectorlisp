import SlispCompiler.Correctness.FullImageApplyLambda4Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual saved-tail bytes need only a nonwrapping two-byte stack decrement. -/
theorem fullImage_apply_lambda_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (applyLambda4 st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 lower
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,show (2 : Word) = BitVec.ofNat 16 2 by rfl,offset]
  rw [(apply_lambda_frame st).2.2.2.2.2.2.2.2.1]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point];omega) (by rw [point];omega) (by rw [point];omega) outside

theorem fullImage_apply_lambda_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 2 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (applyLambda4 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_apply_lambda_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_apply_lambda_byte_frame ss lower upper
    (address := physical (st.segments .ss) offset+1) (Or.inr (by rw [next];omega))
  unfold loadWord read16
  rw [(apply_lambda_frame st).2.2.2.2.2.2.1,first,second]

/-- Only two real stack bytes are charged; all full runtime/spare/code views are derived. -/
theorem fullImage_apply_lambda_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) :
    FullImageCallPre image semantic (applyLambda4 st) limit childReserve environment := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory,parameters⟩ := apply_lambda_frame st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (loadWord st .ds (st.regs .bx+st.regs .ax))
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : (applyLambda4 st).memory = stored.memory := memory
  have sameSegments : (applyLambda4 st).segments = stored.segments := segments
  have heap : MachineHeap (applyLambda4 st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (applyLambda4 st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (applyLambda4 st) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic (applyLambda4 st) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := loadWord st .ds (st.regs .bx+st.regs .ax))
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := loadWord st .ds (st.regs .bx+st.regs .ax))
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := loadWord st .ds (st.regs .bx+st.regs .ax))
  have native : CodeBytesLoaded image (applyLambda4 st) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image (applyLambda4 st) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image (applyLambda4 st) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx

/-- Pairlis's real input has parameters DI, arguments SI and an actual saved tail. -/
structure FullImageApplyLambdaEntryPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : State) (limit reserve : Nat) (environment functionTail parameters : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve environment
  entry : out.ip = 344
  parametersWord : out.regs .di = encodePtr parameters
  parametersBound : PtrInHeap semantic.eval.data.next parameters
  savedTail : loadWord out .ss (out.regs .sp) = encodePtr functionTail
  stack : out.regs .sp = before.regs .sp-2
  arguments : out.regs .si = before.regs .si
  environmentWord : out.regs .dx = before.regs .dx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Source fetch equations and current representation derive the actual values. -/
theorem fullImage_apply_lambda_source_entry {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat}
    {environment function tag functionTail parameters bodyTail : Ptr}
    (compiled : Full.compile text = .ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (covered : 2+childReserve ≤ reserve) (entry : st.ip = 338)
    (functionCell : AssemblyLisp.fetch semantic.eval function = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail = some (parameters,bodyTail))
    (functionWord : st.regs .ax = encodePtr function) :
    FullImageApplyLambdaEntryPost image semantic st (applyLambda4 st) limit childReserve environment functionTail parameters := by
  have common := fullImage_apply_lambda_resources compiled pre covered
  have functionWords := assembly_fetch_words pre.representation.runtime.evaluation functionCell
  have tailWord : loadWord st .ds (st.regs .bx+st.regs .ax) = encodePtr functionTail := by
    rw [pre.bx,functionWord,BitVec.add_comm];exact functionWords.2.2
  have parameterWords := assembly_fetch_words common.representation.runtime.evaluation tailCell
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory,parameterFrame⟩ := apply_lambda_frame st
  have parameterWord : (applyLambda4 st).regs .di = encodePtr parameters := by rw [parameterFrame,tailWord];exact parameterWords.2.1
  have ip : (applyLambda4 st).ip = 344 := by change st.ip+1+2+1+2 = 344;rw [entry];rfl
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have callers : ∀ offset : Word, (st.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
      loadWord (applyLambda4 st) .ss offset = loadWord st .ss offset := by
    intro offset above bounded
    exact fullImage_apply_lambda_caller_word ss (by have := pre.room.lower;omega) pre.room.upper above bounded
  exact ⟨common,ip,parameterWord,parameterWords.1.1,(apply_lambda_saved_tail st).trans tailWord,
    sp,si,dx,segments,flags,callers⟩

end SlispCompiler.Correctness
