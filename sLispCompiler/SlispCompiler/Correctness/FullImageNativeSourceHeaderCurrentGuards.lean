import SlispCompiler.Correctness.FullImageNativeSourceHeaderTotalCpuBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Current semantic CDR fixes the second actual comparator. The state is the
canonical continuation after the first guard; no static/current heap equality
or first-guard success premise is needed for this read/flags identity. -/
theorem fullCompile_native_source_current_cdr_guard
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail head tail : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (word : st.regs .ax=encodePtr (.cell node)) :
    nativeSourceHeaderSecondZero head tail site st=((encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) := by
  have pushed := fullImage_register_push_resources .si (by decide) compiled pre covered
  have fields := assembly_fetch_words pushed.representation.runtime.evaluation cell
  have firstFrame := nativeSourceHeader5_memory_segments head st
  let started := nativeSourceHeaderSecondStart head site st
  have si : started.regs .si=encodePtr (.cell node) := firstFrame.2.2.trans word
  have value : (nativeSourceCdr1 started).regs .ax=encodePtr currentTail := by
    have actual : (nativeSourceCdr1 started).regs .ax=loadWord started .ds (started.regs .si+2) := by
      simp [nativeSourceCdr1,nativeSourceCdrLoadInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
        readOperand,writeOperand,effectiveOffset,setReg,setIp,loadWord]
    rw [actual]
    rw [si]
    change read16 (nativeSourceHeader5 head st).memory (physical ((nativeSourceHeader5 head st).segments .ds) (encodePtr (.cell node)+2))=encodePtr currentTail
    rw [firstFrame.1,congrFun firstFrame.2.1 .ds]
    exact fields.2.2
  change (aluFlags .cmp ((nativeSourceCdr1 started).regs .ax) (BitVec.ofNat 16 (pointerWord tail)) (nativeSourceCdr1 started).flags).zero=_
  rw [value]
  simp only [aluFlags,aluResult]
/-- Both source-derived current field comparisons determine the complete
compiler header count and same CPU/BIOS endpoint for every bounded static node. -/
theorem fullCompile_native_source_header_current_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve childReserve : Nat} {localEnvironment currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (covered : 2+childReserve≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail)) (word : st.regs .ax=encodePtr (.cell node))
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject,image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RuntimeCore.Steps (if ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then
        if ((encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6) st
        (nativeSourceHeaderFinal head tail node site reject st) ∧
      SectorLisp.X86.BiosExecution (if ((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) then
        if ((encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) then 12 else 10 else 6) st
        (nativeSourceHeaderFinal head tail node site reject st) world world [] ∧
      CodeBytesLoaded image (nativeSourceHeaderFinal head tail node site reject st) ∧
      (nativeSourceHeader4 head st).flags.zero=((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) ∧
      nativeSourceHeaderSecondZero head tail site st=((encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(st.regs .sp).toNat := by have := pre.room.lower;omega
  have number : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  obtain ⟨head,tail,reject,original,rejectFound,cpu,bios,code,ip,restored⟩ := fullCompile_native_source_header_total_cpu_bios world
    compiled nodeBound pre.nativeCode pre.codeSegment ss (by rw [number];have := pre.room.upper;omega) found entry
  have car := fullCompile_native_source_header_current_guard (originalHead:=head) compiled pre covered cell word
  have cdr := fullCompile_native_source_current_cdr_guard (head:=head) (tail:=tail) (site:=site) compiled pre covered cell word
  rw [nativeSourceHeaderCount,car.2,cdr] at cpu bios
  exact ⟨head,tail,reject,original,rejectFound,cpu,bios,code,car.2,cdr⟩
end SlispCompiler.Correctness
