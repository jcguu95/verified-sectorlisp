import SlispCompiler.Correctness.FullImagePairlisPrefixKeyboardCpuEvents
import SlispCompiler.Correctness.FullImageNativeCons14CpuKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The same actual Pairlis prefix/round witnesses carry firmware through their
bounded stack stores and two source CONS allocations.
Aided by Muse Spark and Codex. -/
theorem fullCompile_pairlis_round41_keyboard_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve firstReserve secondReserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {world : SectorLisp.X86.BiosWorld} {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world cursor)
    (entry : before.bus.machine.arch.ip=344) (covered : 4+firstReserve≤reserve) (secondCovered : 2+secondReserve≤firstReserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤firstReserve) (secondNativeReserve : 15904≤secondReserve)
    (capacity : semantic.eval.data.next+2<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 41 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
        final.bus.machine.arch limit secondReserve (.cell (semantic.eval.data.next+1)) ∧
      final.bus.machine.arch.ip=344 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr ps ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨allocation,prefixEvents,prefixRun,prefixCore,prefixPost,prefixData,prefixQuiet,prefixStub,prefixKeyboard⟩ :=
    fullCompile_pairlis_prefix7_keyboard_cpu_events auxiliary profiles haltProfile waitProfile compiled pre stub keyboard entry covered parameterCell argumentCell parameterWord argumentWord
      data (by have := pre.room.lower;omega) platform quiet
  have hp : SectorLisp.X86.PtrInHeap semantic.eval.data.next p := by
    cases parameters with
    | atom symbol => cases parameterCell
    | cell a => exact (pre.representation.runtime.evaluation.heap.children a p ps parameterCell).1
  have hq : SectorLisp.X86.PtrInHeap semantic.eval.data.next q := by
    cases arguments with
    | atom symbol => cases argumentCell
    | cell a => exact (pre.representation.runtime.evaluation.heap.children a q qs argumentCell).1
  have lower : 4≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have d1 : (before.bus.machine.arch.regs .sp-(2 : Word)).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have d2 : (before.bus.machine.arch.regs .sp-(2 : Word)-(2 : Word)).toNat=(before.bus.machine.arch.regs .sp-(2 : Word)).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 (by rw [d1];omega)
  have allocationNat : (allocation.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [prefixPost.stack];change (before.bus.machine.arch.regs .sp-(2 : Word)-(2 : Word)).toNat=_;rw [d2,d1];omega
  have allocationHigh : (allocation.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [allocationNat];have := pre.room.upper;omega
  obtain ⟨returned,firstEvents,firstRun,firstCore,firstArch,firstBios,firstCommon,firstIp,firstAx,firstDi,firstSi,firstSp,firstData,firstWords,firstQuiet,firstFrame,firstStub,firstKeyboard⟩ :=
    fullCompile_native_cons14_cpu_keyboard_bios_events (before := allocation) world profiles haltProfile waitProfile compiled prefixPost.common prefixStub prefixKeyboard prefixData prefixPost.entry
      nativeReserve (by omega) staticBound prefixPost.parameterCar prefixPost.argumentCar hp hq allocationHigh platform {prefixQuiet with inputs := rfl}
  obtain ⟨prepEvents,prepRun,prepCore,prepCommon,prepIp,prepAx,prepDi,prepDx,prepSi,prepSp,prepMemory,prepWords,prepQuiet⟩ :=
    fullCompile_pairlis_cons_prep2_cpu_events (before := returned) profiles haltProfile waitProfile compiled firstCommon
      (firstIp.trans prefixPost.returnWord) firstDi
      (SectorLisp.X86.ptrInHeap_mono (show semantic.eval.data.next≤(AssemblyConcrete.runtimeAlloc semantic p q).eval.data.next by change semantic.eval.data.next≤semantic.eval.data.next+1;omega) hq)
      platform {firstQuiet with inputs := rfl}
  let prepared := fullImagePairlisConsPrep2Returned profiles returned
  have prepKeyboard := firstKeyboard.memory_frame prepMemory
  have prepStub := firstStub.memory_frame prepMemory
  have prepData : DataBytesLoaded image prepared.bus.machine.arch := by intro i byte member;rw [prepMemory];exact firstData i byte member
  obtain ⟨callEvent,callRun,callCore,callCommon,callData,callIp,callReturn,callQuiet⟩ :=
    fullCompile_pairlis_second_cons_call_cpu_events (before := prepared) profiles haltProfile waitProfile compiled prepCommon secondCovered prepIp prepData
      (by change 4098≤((fullImagePairlisConsPrep2Returned profiles returned).bus.machine.arch.regs .sp).toNat;have := prepCommon.room.lower;omega) platform {prepQuiet with inputs := rfl}
  let called := fullImagePairlisSecondConsCallReturned profiles prepared
  have callSp : called.bus.machine.arch.regs .sp=allocation.bus.machine.arch.regs .sp := by
    change prepared.bus.machine.arch.regs .sp-2=allocation.bus.machine.arch.regs .sp
    rw [prepSp,firstSp];exact BitVec.add_sub_cancel _ _
  have prepNat : (prepared.bus.machine.arch.regs .sp).toNat=(allocation.bus.machine.arch.regs .sp).toNat+2 := by
    rw [prepSp,firstSp];change (allocation.bus.machine.arch.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have callAx : called.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr localEnvironment :=
    (show called.bus.machine.arch.regs .ax=prepared.bus.machine.arch.regs .ax by rfl).trans (prepAx.trans firstCommon.environmentWord)
  have callDi : called.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next :=
    (show called.bus.machine.arch.regs .di=prepared.bus.machine.arch.regs .di by rfl).trans (prepDi.trans firstAx)
  have callSi : called.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs :=
    (show called.bus.machine.arch.regs .si=prepared.bus.machine.arch.regs .si by rfl).trans (prepSi.trans (firstSi.trans prefixPost.argumentTail))
  have ss : prepared.bus.machine.arch.segments .ss=0x7c0 := by rw [prepCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have callWords (offset : Word) (above : (prepared.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord called.bus.machine.arch .ss offset=SectorLisp.X86.loadWord prepared.bus.machine.arch .ss offset :=
    fullImage_pairlis_second_cons_call_caller_word ss (by have := prepCommon.room.lower;omega) prepCommon.room.upper above bounded
  have decrement : (prepared.bus.machine.arch.regs .sp-2).toNat=(prepared.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by have := prepCommon.room.lower;omega)
  have callStore := fullImage_teletype_stub_stack_store prepStub ss
    (show (prepared.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [decrement];have := prepCommon.room.upper;omega)
    (prepared.bus.machine.arch.ip+3)
  have callStub : FullImageTeletypeStubLoaded called.bus.machine.arch := callStore.memory_frame rfl
  have callKeyboard : FullImageKeyboardEnvironment called.bus.machine.arch world cursor := by
    exact (prepKeyboard.boot_word (offset:=prepared.bus.machine.arch.regs .sp-2)
      (value:=prepared.bus.machine.arch.ip+3) ss (by rw [decrement];have := prepCommon.room.upper;omega)).memory_frame rfl
  obtain ⟨restored,secondEvents,secondRun,secondCore,secondArch,secondBios,secondCommon,secondIp,secondAx,secondDi,secondSi,secondSp,secondData,secondWords,secondQuiet,secondFrame,secondStub,secondKeyboard⟩ :=
    fullCompile_native_cons14_cpu_keyboard_bios_events (before := called) (p := .cell semantic.eval.data.next) (q := localEnvironment)
      world profiles haltProfile waitProfile compiled callCommon callStub callKeyboard callData callIp secondNativeReserve capacity
      (by change image.initialHeap.size≤semantic.eval.data.next+1;omega) callDi callAx
      (by change semantic.eval.data.next<semantic.eval.data.next+1;omega)
      (SectorLisp.X86.ptrInHeap_mono (show semantic.eval.data.next≤(AssemblyConcrete.runtimeAlloc semantic p q).eval.data.next by change semantic.eval.data.next≤semantic.eval.data.next+1;omega) pre.environmentBound)
      (by rw [callSp];exact allocationHigh) platform {callQuiet with inputs := rfl}
  have restoredSp : restored.bus.machine.arch.regs .sp=allocation.bus.machine.arch.regs .sp+2 := secondSp.trans (congrArg (fun word : Word => word+2) callSp)
  have restoredNat : (restored.bus.machine.arch.regs .sp).toNat=(allocation.bus.machine.arch.regs .sp).toNat+2 := by
    rw [restoredSp];change (allocation.bus.machine.arch.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  obtain ⟨final,tailEvents,tailRun,tailCore,tailCommon,tailIp,tailAx,tailDi,tailSi,tailSp,tailMemory,tailWords,tailQuiet⟩ :=
    fullCompile_pairlis_round_tail3_cpu_events (newEnvironment := .cell (semantic.eval.data.next+1)) profiles haltProfile waitProfile compiled secondCommon
      (secondIp.trans callReturn) secondAx (by change semantic.eval.data.next+1<semantic.eval.data.next+2;omega)
      (by rw [restoredNat,allocationNat];have := pre.room.upper;omega) platform {secondQuiet with inputs := rfl}
  have saved : SectorLisp.X86.loadWord restored.bus.machine.arch .ss (restored.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr ps := by
    rw [secondWords _ (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),callWords _ (by rw [restoredNat,prepNat];omega) (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),prepWords]
    rw [firstWords _ (by rw [restoredNat,allocationNat];have := pre.room.upper;omega),restoredSp]
    exact prefixPost.parameterTail
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    rw [tailSp,restoredSp,prefixPost.stack,BitVec.sub_sub]
    change (before.bus.machine.arch.regs .sp-(4 : Word))+(2 : Word)+(2 : Word)=before.bus.machine.arch.regs .sp
    rw [BitVec.add_assoc];exact BitVec.sub_add_cancel _ _
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (tailWords offset).trans ((secondWords offset bounded).trans ((callWords offset (by rw [prepNat,allocationNat];omega) bounded).trans
      ((prepWords offset).trans ((firstWords offset bounded).trans (prefixPost.callerWords offset above bounded)))))
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [tailMemory];exact secondData i byte member
  exact ⟨final,_,RunControl.steps_trans prefixRun (RunControl.steps_trans firstRun (RunControl.steps_trans prepRun
      (RunControl.steps_trans (.next callRun (.refl _)) (RunControl.steps_trans secondRun tailRun)))),
    fullImageConsCpu_steps_trans prefixCore (fullImageConsCpu_steps_trans firstCore (fullImageConsCpu_steps_trans prepCore
      (fullImageConsCpu_steps_trans (.succ callCore (.zero _)) (fullImageConsCpu_steps_trans secondCore tailCore)))),
    tailCommon,tailIp,tailAx,tailDi.trans saved,tailSi.trans (secondSi.trans callSi),stack,callers,loaded,
    {tailQuiet with inputs := tailQuiet.inputs.trans (secondQuiet.inputs.trans (callQuiet.inputs.trans (prepQuiet.inputs.trans (firstQuiet.inputs.trans prefixQuiet.inputs))))},secondStub.memory_frame tailMemory,secondKeyboard.memory_frame tailMemory⟩

theorem fullCompile_pairlis_round41_uniform_keyboard_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat}
    {parameters arguments p ps q qs localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {world : SectorLisp.X86.BiosWorld} {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world cursor)
    (entry : before.bus.machine.arch.ip=344)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr parameters)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15910≤reserve)
    (capacity : semantic.eval.data.next+2<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 41 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc (AssemblyConcrete.runtimeAlloc semantic p q) (.cell semantic.eval.data.next) localEnvironment)
        final.bus.machine.arch limit reserve (.cell (semantic.eval.data.next+1)) ∧
      final.bus.machine.arch.ip=344 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr ps ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr qs ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world cursor := by
  obtain ⟨final,events,steps,core,common,ip,ax,di,si,sp,words,loaded,resumed,firmware,finalKeyboard⟩ :=
    fullCompile_pairlis_round41_keyboard_cpu_events (firstReserve := reserve-4) (secondReserve := reserve-6)
      auxiliary profiles haltProfile waitProfile compiled pre stub keyboard entry (by omega) (by omega) parameterCell argumentCell parameterWord argumentWord data
      (by omega) (by omega) capacity staticBound platform quiet
  exact ⟨final,events,steps,core,pre.recover_pairlis_room common sp,ip,ax,di,si,sp,words,loaded,resumed,firmware,finalKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_pairlis_round41_keyboard_cpu_events
#print axioms SlispCompiler.Correctness.fullCompile_pairlis_round41_uniform_keyboard_cpu_events
