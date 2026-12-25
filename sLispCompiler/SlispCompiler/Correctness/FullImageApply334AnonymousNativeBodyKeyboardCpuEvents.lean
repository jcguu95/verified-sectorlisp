import SlispCompiler.Correctness.FullImageAnonymousPairlisStoreKeyboard
import SlispCompiler.Correctness.FullImageApplyDispatchCallerCpuEvents
import SlispCompiler.Correctness.FullImageApplyLambda4CpuEvents
import SlispCompiler.Correctness.FullImageApplyLambdaResources
import SlispCompiler.Correctness.FullImagePairlisBodyNativeKeyboardCpuEvents
import SlispCompiler.Correctness.FullImagePairlisDataFrame
import SlispCompiler.Correctness.FullImageCurrentDataFrame

/- Apply334 constructs its anonymous body entry with the actual caller word.
No435 prefix or440 return is imposed. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_apply334_anonymous_native_body_keyboard_cpu_events
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve address : Nat}
    {values localEnvironment tag functionTail parameters savedBodyTail ignored bodyTail body rest extended : Ptr} {out : Lisp.State}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (_stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {world : SectorLisp.X86.BiosWorld} {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world cursor)
    (entry : before.bus.machine.arch.ip=334)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.cell address))
    (valuesWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (parameterCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (paired : AssemblyLisp.Pairlis semantic.eval.data parameters values localEnvironment out extended)
    (currentTail : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic out).eval bodyTail=some (body,rest))
    (covered : 2+childReserve≤reserve) (nativeReserve : 15910≤childReserve)
    (capacity : out.next<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rounds final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (41*rounds+12) before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimePairlis semantic out) final.bus.machine.arch limit childReserve extended ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap out.next body ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr extended ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨dispatchEvents,dispatchRun,dispatchCore,dispatchArch,dispatchCommon,dispatchIP,frame,dispatchQuiet⟩ :=
    fullCompile_apply_dispatch2_caller_cpu_events auxiliary profiles haltProfile waitProfile compiled pre entry functionWord platform quiet
  let dispatched := fullImageApplyDispatch2Returned auxiliary profiles before
  have addressBound : address<8192 := by
    change address<semantic.eval.data.next at functionBound
    have := pre.representation.runtime.evaluation.heap.capacity;omega
  have high : ¬(SectorLisp.X86.encodePtr (.cell address)).toNat<32768 := by
    change ¬(SectorLisp.X86.encodeCell address).toNat<32768
    rw [SectorLisp.X86.encodeCell_toNat addressBound];omega
  have lambdaEntry : dispatched.bus.machine.arch.ip=338 := by simpa only [high,↓reduceIte] using dispatchIP
  obtain ⟨lambdaEvents,lambdaRun,lambdaCore,lambdaArch,lambdaIP,lambdaQuiet⟩ :=
    fullCompile_apply_lambda4_cpu_events profiles haltProfile waitProfile compiled dispatchCommon lambdaEntry platform {dispatchQuiet with inputs:=rfl}
  let middle := fullImageApplyLambda4Returned profiles dispatched
  have lambdaPost : FullImageApplyLambdaEntryPost image semantic dispatched.bus.machine.arch middle.bus.machine.arch
      limit childReserve localEnvironment functionTail parameters := by
    rw [lambdaArch]
    exact fullImage_apply_lambda_source_entry compiled dispatchCommon covered lambdaEntry functionCell parameterCell
      ((congrFun frame.registers .ax).trans functionWord)
  have dispatchedData := data.readonly frame.memory
  have middleData : DataBytesLoaded image middle.bus.machine.arch := by
    rw [lambdaArch]
    exact dispatchedData.fullImage_lambda compiled
      (by rw [dispatchCommon.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
      (by rw [dispatchCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
      (by have := dispatchCommon.room.lower;have := dispatchCommon.room.spare;omega) dispatchCommon.room.upper
  have middleKeyboard : FullImageKeyboardEnvironment middle.bus.machine.arch world cursor := by
    rw [lambdaArch]
    exact (keyboard.memory_frame frame.memory).fullImage_lambda compiled
      (by rw [dispatchCommon.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
      (by rw [dispatchCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl)
      (by have := dispatchCommon.room.lower;have := dispatchCommon.room.spare;omega) dispatchCommon.room.upper
  have middleStub := middleKeyboard.stub
  have middleNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [lambdaPost.stack,congrFun frame.registers .sp]
    exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [middleNat];omega
  obtain ⟨rounds,final,bodyEvents,bodyRun,bodyCore,common,bodyIP,bodyWord,bodyBound,extendedWord,tailWord,stack,returnWord,
      bodyWords,loaded,bodyQuiet,bodyStub,bodyKeyboard⟩ :=
    fullCompile_pairlis_body_semantics_native_keyboard_cpu_events paired auxiliary profiles haltProfile waitProfile compiled rfl lambdaPost.common middleStub middleKeyboard lambdaPost.entry
      lambdaPost.parametersWord (lambdaPost.arguments.trans ((congrFun frame.registers .si).trans valuesWord)) middleData nativeReserve capacity staticBound
      middleUpper lambdaPost.savedTail currentTail currentBody platform {lambdaQuiet with inputs:=rfl}
  have originalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [stack,lambdaPost.stack,BitVec.sub_add_cancel];exact congrFun frame.registers .sp
  have prefixWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    exact (lambdaPost.callerWords offset (by rw [frame.registers];exact above) bounded).trans
      (by dsimp only [dispatched];simp only [SectorLisp.X86.loadWord,frame.memory,frame.segments])
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (bodyWords offset (by rw [middleNat];omega) bounded).trans (prefixWords offset above bounded)
  have core : SectorLisp.X86.RuntimeCore.Steps (41*rounds+12) before.bus.machine.arch final.bus.machine.arch := by
    simpa only [show 2+(4+(41*rounds+6))=41*rounds+12 by omega] using
      fullImageConsCpu_steps_trans dispatchCore (fullImageConsCpu_steps_trans lambdaCore bodyCore)
  exact ⟨rounds,final,_,RunControl.steps_trans dispatchRun (RunControl.steps_trans lambdaRun bodyRun),core,common,bodyIP,bodyWord,bodyBound,
    extendedWord,tailWord,originalSP,by rw [originalSP];exact callers _ (Nat.le_refl _) pre.room.upper,callers,loaded,
    {bodyQuiet with inputs:=bodyQuiet.inputs.trans (lambdaQuiet.inputs.trans dispatchQuiet.inputs)},bodyStub,bodyKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply334_anonymous_native_body_keyboard_cpu_events
