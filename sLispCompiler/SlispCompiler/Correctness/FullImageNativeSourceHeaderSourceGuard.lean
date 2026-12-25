import SlispCompiler.Correctness.FullImageNativeSourcePushBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Current source memory, after charging the real saved-SI store, determines
LOAD AX and the first guard. It is compared with the compiler's original head;
no equality between the current and original source heaps is presumed. -/
theorem fullCompile_native_source_header_current_guard
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node limit reserve childReserve : Nat} {localEnvironment currentHead currentTail originalHead : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (covered : 2+childReserve≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : st.regs .ax=encodePtr (.cell node)) :
    (nativeSourceHeader3 st).regs .ax=encodePtr currentHead ∧
    (nativeSourceHeader4 originalHead st).flags.zero=
      ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord originalHead))==0) := by
  have pushed := fullImage_register_push_resources .si (by decide) compiled pre covered
  have fields := assembly_fetch_words pushed.representation.runtime.evaluation cell
  have loaded : (nativeSourceHeader3 st).regs .ax=loadWord (nativeSourceCellAfterPush st) .ds (encodePtr (.cell node)) := by
    simp [nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellAfterPush,nativeSourceCellPushInstruction,
      nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,storeWord,setMemory,word,loadWord]
  have value : (nativeSourceHeader3 st).regs .ax=encodePtr currentHead := loaded.trans fields.2.1
  refine ⟨value,?_⟩
  change (aluFlags .cmp ((nativeSourceHeader3 st).regs .ax) (BitVec.ofNat 16 (pointerWord originalHead)) (nativeSourceHeader3 st).flags).zero=_
  rw [value]
  simp only [aluFlags,aluResult]
/-- Source-derived guards select both actual JNE slots for every compiler
static member. Modified source heads are allowed; both outcomes are retained. -/
theorem fullCompile_native_source_header_source_cpu
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (covered : 2+childReserve≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : st.regs .ax=encodePtr (.cell node))
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ originalHead originalTail reject,
      image.initialHeap.toList[node]?=some (originalHead,originalTail) ∧
      lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps 5 st (nativeSourceHeader5 originalHead st) ∧
      CodeBytesLoaded image (nativeSourceHeader5 originalHead st) ∧
      (nativeSourceHeader3 st).regs .ax=encodePtr currentHead ∧
      (((encodePtr currentHead-BitVec.ofNat 16 (pointerWord originalHead))==0)=true →
        (nativeSourceHeader5 originalHead st).ip=BitVec.ofNat 16 (site+12)) ∧
      (((encodePtr currentHead-BitVec.ofNat 16 (pointerWord originalHead))==0)=false →
        (nativeSourceHeader5 originalHead st).ip=BitVec.ofNat 16 (site+15)) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(st.regs .sp).toNat := by have := pre.room.lower;omega
  have number : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  obtain ⟨head,tail,reject,original,rejectLabel,cpu,code,bound,sp,si,saved,matched,mismatched⟩ :=
    fullCompile_native_source_header5_cpu compiled nodeBound pre.nativeCode pre.codeSegment ss
      (by rw [number];have := pre.room.upper;omega) found entry
  have guard := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  exact ⟨head,tail,reject,original,rejectLabel,cpu,code,guard.1,
    fun h => matched (guard.2.trans h),fun h => mismatched (guard.2.trans h)⟩
end SlispCompiler.Correctness
