import SlispCompiler.Correctness.FullImageNativeSourceDispatchCpuBios
import SlispCompiler.Correctness.FullImageApplicationPush3BiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
private theorem nativeSourceMovePop_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr} (node : Nat)
    (pre : FullImageCallPre image semantic st limit reserve environment) (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (nativeSourceMovePop node st) limit (reserve+2) environment := by
  have moved : FullImageCallPre image semantic (RuntimeCore.execute false (nativeSourceCellRejectTargetInstruction node) 3 st) limit reserve environment :=
    pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  exact moved.pop_si_restore upper
private theorem nativeSourceReject_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve : Nat} {environment : Ptr} (node reject label5 : Nat)
    (pre : FullImageCallPre image semantic st limit reserve environment) (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (nativeSourceRejectFinal node reject label5 st) limit (reserve+2) environment := by
  have restored := nativeSourceMovePop_resources node pre upper
  exact restored.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
private theorem nativeSourceTail_frames (node reject label5 : Nat) (st : State) :
    (nativeSourceMovePop node st).memory=st.memory ∧ (nativeSourceMovePop node st).segments=st.segments ∧
    (nativeSourceRejectFinal node reject label5 st).memory=st.memory ∧ (nativeSourceRejectFinal node reject label5 st).segments=st.segments := ⟨rfl,rfl,rfl,rfl⟩
/-- Both concrete tails release the saved SI bytes; neither guard outcome
changes heap, namespace, environment, patched runtime or caller stack words. -/
theorem fullCompile_native_source_dispatch_resources
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (head tail : Ptr) (node site reject label5 : Nat)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (data : DataBytesLoaded image st) (covered : 2+childReserve≤reserve) (floor : 4098≤(st.regs .sp).toNat) :
    FullImageCallPre image semantic (nativeSourceDispatchFinal head tail node site reject label5 st) limit (childReserve+2) localEnvironment ∧
    DataBytesLoaded image (nativeSourceDispatchFinal head tail node site reject label5 st) ∧
    (∀ offset : Word,(st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (nativeSourceDispatchFinal head tail node site reject label5 st) .ss offset=loadWord st .ss offset) := by
  let guarded := nativeSourceGuardFinal head tail site reject st
  have frame := nativeSourceGuardFinal_frame head tail site reject st
  have saved := nativeSourceGuardFinal_saved head tail site reject st
  have pushed : FullImageCallPre image semantic (nativeSourceCellAfterPush st) limit childReserve localEnvironment :=
    fullImage_register_push_resources .si (by decide) compiled pre covered
  have common : FullImageCallPre image semantic guarded limit childReserve localEnvironment :=
    pushed.readonly_register_frame frame.1 frame.2.1
      (frame.2.2.2 .cx (by decide) (by decide)) (frame.2.2.2 .bp (by decide) (by decide))
      (frame.2.2.2 .sp (by decide) (by decide)) (frame.2.2.2 .bx (by decide) (by decide))
      (frame.2.2.2 .dx (by decide) (by decide)) frame.2.2.1
  have number : (guarded.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [saved.1];exact word_decrement_toNat _ 2 (by omega)
  have upper : (guarded.regs .sp).toNat+3<32768 := by rw [number];have := pre.room.upper;omega
  have restored := nativeSourceMovePop_resources node common upper
  have tailFrames := nativeSourceTail_frames node reject label5 guarded
  have finalCommon : FullImageCallPre image semantic (nativeSourceDispatchFinal head tail node site reject label5 st) limit (childReserve+2) localEnvironment := by
    cases passed : nativeSourceGuardPassed head tail site st
    · have jumped : FullImageCallPre image semantic (nativeSourceRejectFinal node reject label5 guarded) limit (childReserve+2) localEnvironment :=
        nativeSourceReject_resources node reject label5 common upper
      simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using jumped
    · simpa only [nativeSourceDispatchFinal,passed,guarded,Bool.false_eq_true,↓reduceIte] using restored
  have memory : (nativeSourceDispatchFinal head tail node site reject label5 st).memory=(nativeSourceCellAfterPush st).memory := by
    cases passed : nativeSourceGuardPassed head tail site st
    · simp only [nativeSourceDispatchFinal,passed,Bool.false_eq_true,↓reduceIte]
      change (nativeSourceRejectFinal node reject label5 guarded).memory=_
      exact tailFrames.2.2.1.trans frame.1
    · simp only [nativeSourceDispatchFinal,passed,Bool.false_eq_true,↓reduceIte]
      change (nativeSourceMovePop node guarded).memory=_
      exact tailFrames.1.trans frame.1
  have segments : (nativeSourceDispatchFinal head tail node site reject label5 st).segments=st.segments := by
    cases passed : nativeSourceGuardPassed head tail site st
    · simp only [nativeSourceDispatchFinal,passed,Bool.false_eq_true,↓reduceIte]
      change (nativeSourceRejectFinal node reject label5 guarded).segments=_
      exact tailFrames.2.2.2.trans frame.2.1
    · simp only [nativeSourceDispatchFinal,passed,Bool.false_eq_true,↓reduceIte]
      change (nativeSourceMovePop node guarded).segments=_
      exact tailFrames.2.1.trans frame.2.1
  have pushedData : DataBytesLoaded image (nativeSourceCellAfterPush st) := fullImage_application_push_data .si (by decide) compiled pre data floor
  have finalData : DataBytesLoaded image (nativeSourceDispatchFinal head tail node site reject label5 st) := by
    intro i byte member;rw [memory];exact pushedData i byte member
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  refine ⟨finalCommon,finalData,?_⟩
  intro offset above bounded
  change read16 (nativeSourceDispatchFinal head tail node site reject label5 st).memory (physical ((nativeSourceDispatchFinal head tail node site reject label5 st).segments .ss) offset)=_
  rw [memory,congrFun segments .ss]
  exact fullImage_register_push_caller_word .si (by decide) ss (by omega) pre.room.upper above bounded
/-- Compiler CPU/BIOS execution and full resources refer to the same constructed
endpoint, with unchanged BIOS world and no observable events in this header. -/
theorem fullCompile_native_source_dispatch_cpu_bios_resources (world : BiosWorld)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (data : DataBytesLoaded image st)
    (covered : 2+childReserve≤reserve) (floor : 4098≤(st.regs .sp).toNat)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : st.ip=BitVec.ofNat 16 site) :
    ∃ head tail reject label5,image.initialHeap.toList[node]?=some (head,tail) ∧
      lookupLabel image.labels (10000+node)=.ok reject ∧ lookupLabel image.labels 5=.ok label5 ∧
      RuntimeCore.Steps (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) ∧
      SectorLisp.X86.BiosExecution (nativeSourceDispatchCount head tail site st) st (nativeSourceDispatchFinal head tail node site reject label5 st) world world [] ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).ip=BitVec.ofNat 16 (if nativeSourceGuardPassed head tail site st then site+37 else label5) ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .ax=BitVec.ofNat 16 (32768+4*node) ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .sp=st.regs .sp ∧
      (nativeSourceDispatchFinal head tail node site reject label5 st).regs .si=st.regs .si ∧
      FullImageCallPre image semantic (nativeSourceDispatchFinal head tail node site reject label5 st) limit (childReserve+2) localEnvironment ∧
      DataBytesLoaded image (nativeSourceDispatchFinal head tail node site reject label5 st) ∧
      (∀ offset : Word,(st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        loadWord (nativeSourceDispatchFinal head tail node site reject label5 st) .ss offset=loadWord st .ss offset) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have number : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have upper : (st.regs .sp-2).toNat+1<32768 := by
    rw [number];have := pre.room.upper;omega
  obtain ⟨head,tail,reject,label5,cell,rejectFound,labelFound,cpu,bios,ip,ax,sp,si,code⟩ :=
    fullCompile_native_source_dispatch_cpu_bios world compiled nodeBound pre.nativeCode pre.codeSegment ss upper found entry
  obtain ⟨common,finalData,caller⟩ := fullCompile_native_source_dispatch_resources head tail node site reject label5 compiled pre data covered floor
  exact ⟨head,tail,reject,label5,cell,rejectFound,labelFound,cpu,bios,ip,ax,sp,si,common,finalData,caller⟩
end SlispCompiler.Correctness
