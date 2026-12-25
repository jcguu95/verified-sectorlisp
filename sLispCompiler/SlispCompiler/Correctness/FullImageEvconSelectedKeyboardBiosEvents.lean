import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageEvconSelectedPushLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSelectedBodyLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSelectedNativeBodyBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageCurrentDataFrame
/- Actual selected clause PUSH/read/POP/patch transfer retains source body,
caller/resources/data and firmware at native Eval. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
theorem fullCompile_evcon_selected_push_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clause ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImageEvconSelectedPushReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_selected_push_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImageEvconSelectedPushArch before.bus.machine.arch := fullImage_evcon_selected_push_returned_arch profiles before
  have cpu := fullCompile_evcon_selected_push_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : fullImageEvconSelectedPushValue before.bus.machine.arch=SectorLisp.X86.encodePtr clause := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di+0)=_
    have zero : before.bus.machine.arch.regs .di+0=before.bus.machine.arch.regs .di := by simp
    rw [zero,clausesWord];exact fields.2.1
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clause := by
    rw [arch,fullImage_evcon_selected_push_saved,value]
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch];exact fullImage_evcon_selected_push_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,by rw [offset];have := pre.room.upper;omega⟩
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_evcon_selected_push_caller_word ss lower pre.room.upper above bounded
  have ip : final.bus.machine.arch.ip=404 := by rw [arch];change before.bus.machine.arch.ip+2=404;rw [entry];rfl
  have world : final.world=final.bus.machine.arch.memory := by rw [arch,fullImage_evcon_selected_push_memory];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨world,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=404 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_selected_push_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_evcon_selected_push_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    rw [arch]
    have stored := data.fullImage_stack_store compiled layout (value:=fullImageEvconSelectedPushValue before.bus.machine.arch) (by rw [offset];have := pre.room.upper;omega)
    intro i byte found
    rw [fullImage_evcon_selected_push_memory]
    exact stored i byte found
  have firmware : FullImageTeletypeStubLoaded final.bus.machine.arch := by
    rw [arch]
    exact (fullImage_teletype_stub_stack_store stub ss (by rw [offset];have := pre.room.upper;omega)
      (fullImageEvconSelectedPushValue before.bus.machine.arch)).memory_frame (fullImage_evcon_selected_push_memory _)
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    rw [arch]
    exact (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=fullImageEvconSelectedPushValue before.bus.machine.arch) ss
      (by rw [offset];have := pre.room.upper;omega)).memory_frame (fullImage_evcon_selected_push_memory _)
  refine ⟨final,_,run,core,bios,ip,?_,?_,saved,common,callers,resumed,loaded,firmware,finalKeyboard⟩
  · rw [arch];rfl
  · intro reg distinct;rw [arch]
    simp [fullImageEvconSelectedPushArch,fullImageEvconSelectedPushInstruction,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]


theorem fullCompile_evcon_selected_body_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (tailCell : AssemblyLisp.fetch semantic.eval clause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,bodyRest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xe9 409 410 ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushIP,pushSP,pushRegs,saved,pushCommon,pushWords,pushQuiet,pushData,pushStub,pushKeyboard⟩ :=
    fullCompile_evcon_selected_push_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pre stub keyboard data entry covered dataLower clausesCell clausesWord platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have pushedNat : (pushed.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [pushSP];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (pushed.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [pushedNat];have := pre.room.upper;omega
  have freshPush : FullImageGcRecursiveEventQuiet pushed pushed := {pushQuiet with inputs:=rfl}
  obtain ⟨final,suffixEvents,suffixRun,suffixCore,suffixBios,common,ip,ax,bound,di,sp,si,memory,words,resumed⟩ :=
    fullCompile_evcadr3_source_live_bios_events biosWorld profiles haltProfile waitProfile compiled pushCommon pushIP upper saved tailCell bodyCell platform freshPush
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [sp,pushSP,BitVec.sub_add_cancel]
  have parentRoom : SectorLisp.X86.RuntimeStackRoom semantic final.bus.machine.arch limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [finalSP];exact pre.room.lower
    · rw [finalSP];exact pre.room.upper
    · rw [finalSP];exact pre.room.spare
    · intro symbol car cdr found;rw [finalSP];exact pre.room.atomic symbol car cdr found
  have restored : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := {common with room:=parentRoom}
  have appended := SectorLisp.X86.bios_execution_append pushBios suffixBios
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  exact ⟨final,_,.next pushRun suffixRun,.succ pushCore suffixCore,bios,ip,ax,bound,di,finalSP,
    si.trans (pushRegs .si (by decide)),restored,
    fun offset above bounded => (words offset).trans (pushWords offset above bounded),
    {resumed with inputs:=resumed.inputs.trans pushQuiet.inputs},pushData.readonly memory,pushStub.memory_frame memory,pushKeyboard.memory_frame memory⟩


theorem fullCompile_evcon_selected_native_body_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (tailCell : AssemblyLisp.fetch semantic.eval clause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,bodyRest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨selected,firstEvents,firstRun,firstCore,firstBios,firstIP,firstAX,bodyBound,firstDI,firstSP,firstSI,firstCommon,firstWords,firstQuiet,firstData,firstStub,firstKeyboard⟩ :=
    fullCompile_evcon_selected_body_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pre stub keyboard data entry covered dataLower
      clausesCell tailCell bodyCell clausesWord platform quiet
  have ready : FullImagePairlisQueuedQuiet selected selected 0xe9 409 410 := {firstQuiet with inputs:=rfl}
  obtain ⟨final,patchEvents,patchRun,patchCore,patchBios,arch,common,loaded,words,resumed⟩ :=
    fullCompile_eval_patch_queued_bios_events biosWorld profiles haltProfile waitProfile compiled firstCommon firstData firstIP platform ready
  have appended := SectorLisp.X86.bios_execution_append firstBios patchBios
  have bios : SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  refine ⟨final,_,RunControl.steps_trans firstRun patchRun,fullImageGcArchitectureCore_steps_trans firstCore patchCore,
    bios,?_,?_,bodyBound,?_,?_,?_,common,loaded,
    fun offset above bounded => (words offset).trans (firstWords offset above bounded),
    {resumed with inputs:=resumed.inputs.trans firstQuiet.inputs},firstStub.memory_frame (by rw [arch];rfl),firstKeyboard.memory_frame (by rw [arch];rfl)⟩
  · rw [arch];rfl
  · rw [arch];exact firstAX
  · rw [arch];exact firstDI
  · rw [arch];exact firstSP
  · rw [arch];exact firstSI


theorem fullCompile_evcon_return_selected_native_body_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=397)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (covered : 2+childReserve≤reserve) (dataLower : 4096≤(before.bus.machine.arch.regs .sp).toNat)
    (nonNil : before.bus.machine.arch.regs .ax≠0)
    (saved : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (tailCell : AssemblyLisp.fetch semantic.eval clause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,bodyRest))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 8 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨dispatched,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchIP,dispatchDI,dispatchSP,dispatchRegs,
    dispatchCommon,dispatchWords,dispatchQuiet,dispatchMemory,dispatchStub⟩ :=
    fullCompile_evcon_return_dispatch_firmware_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre stub entry upper platform quiet
  have dispatchData := data.readonly dispatchMemory
  have selectedIP : dispatched.bus.machine.arch.ip=402 := by
    rw [dispatchIP]
    split
    · rename_i zero;exact False.elim (nonNil zero)
    · rfl
  have clausesWord : dispatched.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses := dispatchDI.trans saved
  have dispatchNat : (dispatched.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [dispatchSP]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two];have := (before.bus.machine.arch.regs .sp).isLt;omega
  have floor : 4098≤(dispatched.bus.machine.arch.regs .sp).toNat := by rw [dispatchNat];omega
  have freshDispatch : FullImageGcRecursiveEventQuiet dispatched dispatched := {dispatchQuiet with inputs:=rfl}
  have dispatchKeyboard := keyboard.memory_frame dispatchMemory
  obtain ⟨final,selectedEvents,selectedRun,selectedCore,selectedBios,finalIP,bodyWord,bodyBound,tailWord,finalSP,finalSI,common,loaded,selectedWords,resumed,firmware,finalKeyboard⟩ :=
    fullCompile_evcon_selected_native_body_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled dispatchCommon dispatchStub dispatchKeyboard dispatchData selectedIP
      covered floor clausesCell tailCell bodyCell clausesWord platform freshDispatch
  have appended := SectorLisp.X86.bios_execution_append dispatchBios selectedBios
  have bios : SectorLisp.X86.BiosExecution 8 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  exact ⟨final,_,RunControl.steps_trans dispatchRun selectedRun,fullImageGcArchitectureCore_steps_trans dispatchCore selectedCore,
    bios,finalIP,bodyWord,bodyBound,tailWord,finalSP.trans dispatchSP,finalSI.trans (dispatchRegs .si (by decide) (by decide)),common,loaded,
    fun offset above bounded => (selectedWords offset (by rw [dispatchNat];exact above) bounded).trans (dispatchWords offset),
    {resumed with inputs:=resumed.inputs.trans dispatchQuiet.inputs},firmware,finalKeyboard⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_selected_push_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_selected_body_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_selected_native_body_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_evcon_return_selected_native_body_keyboard_bios_events
