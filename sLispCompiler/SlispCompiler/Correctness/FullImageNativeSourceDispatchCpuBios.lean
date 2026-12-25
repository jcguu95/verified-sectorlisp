import SlispCompiler.Correctness.FullImageNativeSourceGuardFrames
import SlispCompiler.Correctness.FullImageNativeSourceRejectCpuBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
def nativeSourceDispatchCount (head tail : Ptr) (site : Nat) (st : State) : Nat :=
  if nativeSourceGuardPassed head tail site st then 12 else if (nativeSourceHeader4 head st).flags.zero then 13 else 9
def nativeSourceDispatchFinal (head tail : Ptr) (node site reject label5 : Nat) (st : State) : State :=
  let guarded := nativeSourceGuardFinal head tail site reject st
  if nativeSourceGuardPassed head tail site st then nativeSourceMovePop node guarded
  else nativeSourceRejectFinal node reject label5 guarded
/-- Both guards and the compiler's real rejection tail construct total execution
9/13/12 to common dispatch or native body, always restoring the original SI/SP.
No accepted comparison or successful history is a premise. -/
theorem fullCompile_native_source_dispatch_cpu_bios (world : BiosWorld)
    {text : String} {image : Image} {st : State} {node site : Nat}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (ss : st.segments .ss=0x7c0) (upper : (st.regs .sp-2).toNat+1<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject label5,image.initialHeap.toList[node]?=some (head,tail) ∧
      lookupLabel image.labels (10000+node)=.ok reject ∧ lookupLabel image.labels 5=.ok label5 ∧
      RuntimeCore.Steps (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) ∧
      SectorLisp.X86.BiosExecution (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) world world [] ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).ip=BitVec.ofNat 16 (if nativeSourceGuardPassed head tail site st then site+37 else label5) ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .sp=st.regs .sp ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .si=st.regs .si ∧
      CodeBytesLoaded image (nativeSourceDispatchFinal head tail node site reject label5 st) := by
  obtain ⟨head,tail,reject,cell,rejectFound,headerCpu,headerBios,headerCode,headerIP,success⟩ :=
    fullCompile_native_source_header_total_cpu_bios world compiled nodeBound code cs ss upper found entry
  obtain ⟨actual,label5,actualFound,labelFound,base,window⟩ := fullCompile_nativeSourceCellRejectTailCode compiled node nodeBound
  have rejectEq : actual=reject := by rw [rejectFound] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  cases passed : nativeSourceGuardPassed head tail site st
  · have notPassed := passed
    unfold nativeSourceGuardPassed at notPassed
    have rejected : nativeSourceHeaderFinal head tail node site reject st=nativeSourceGuardFinal head tail site reject st := by
      cases first : (nativeSourceHeader4 head st).flags.zero
      · simp only [nativeSourceHeaderFinal,nativeSourceGuardFinal,first,Bool.false_eq_true,↓reduceIte]
      · have second := notPassed
        rw [first,Bool.true_and] at second
        simp only [nativeSourceHeaderFinal,nativeSourceGuardFinal,first,second,Bool.false_eq_true,↓reduceIte]
    let guarded := nativeSourceGuardFinal head tail site reject st
    have guardCode : CodeBytesLoaded image guarded := by simpa only [guarded,rejected] using headerCode
    have guardIP : guarded.ip=BitVec.ofNat 16 reject := by
      rw [notPassed] at headerIP
      simpa only [rejected,Bool.false_eq_true,↓reduceIte] using headerIP
    have frame := nativeSourceGuardFinal_frame head tail site reject st
    have saved := nativeSourceGuardFinal_saved head tail site reject st
    have guardCs : guarded.segments .cs=BitVec.ofNat 16 image.executionSegment := (congrFun frame.2.1 .cs).trans cs
    obtain ⟨otherLabel,otherFound,tailCpu,tailBios,tailIP,ax,sp,si,tailCode,mem,seg,words⟩ :=
      fullCompile_native_source_reject_cpu_bios world compiled nodeBound guardCode guardCs rejectFound guardIP
    have same : otherLabel=label5 := by rw [labelFound] at otherFound;exact (Except.ok.inj otherFound).symm
    subst otherLabel
    rw [rejected] at headerCpu
    have total := fullImageConsCpu_steps_trans headerCpu tailCpu
    have count : nativeSourceHeaderCount head tail site st+3=nativeSourceDispatchCount head tail site st := by
      cases first : (nativeSourceHeader4 head st).flags.zero
      · simp only [nativeSourceHeaderCount,nativeSourceDispatchCount,passed,first,Bool.false_eq_true,↓reduceIte]
      · have second := notPassed
        rw [first,Bool.true_and] at second
        simp only [nativeSourceHeaderCount,nativeSourceDispatchCount,passed,first,second,Bool.false_eq_true,↓reduceIte]
    have cpu : RuntimeCore.Steps (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) := by
      rw [count] at total
      simpa only [nativeSourceDispatchFinal,passed,guarded,rejected,Bool.false_eq_true,↓reduceIte] using total
    have restoredSp : (nativeSourceRejectFinal node reject label5 guarded).regs .sp=st.regs .sp := by
      rw [sp,saved.1];exact BitVec.sub_add_cancel _ _
    have restoredSi : (nativeSourceRejectFinal node reject label5 guarded).regs .si=st.regs .si := si.trans saved.2
    exact ⟨head,tail,reject,label5,cell,rejectFound,labelFound,cpu,bios_execution_base_steps cpu world,
      by simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using tailIP,
      by simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using ax,
      by simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using restoredSp,
      by simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using restoredSi,
      by simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using tailCode⟩
  · have fields := passed
    unfold nativeSourceGuardPassed at fields
    have first : (nativeSourceHeader4 head st).flags.zero=true := (Bool.and_eq_true_iff.mp fields).1
    have second : nativeSourceHeaderSecondZero head tail site st=true := (Bool.and_eq_true_iff.mp fields).2
    have cpu : RuntimeCore.Steps (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) := by
      simpa only [nativeSourceDispatchCount,nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderCount,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using headerCpu
    rw [fields] at headerIP
    have restored := success first second
    exact ⟨head,tail,reject,label5,cell,rejectFound,labelFound,cpu,bios_execution_base_steps cpu world,
      by simpa only [nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using headerIP,
      by simpa only [nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using restored.1,
      by simpa only [nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using restored.2.1,
      by simpa only [nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using restored.2.2,
      by simpa only [nativeSourceDispatchFinal,nativeSourceGuardFinal,nativeSourceHeaderFinal,passed,first,second,Bool.false_eq_true,↓reduceIte] using headerCode⟩
end SlispCompiler.Correctness
