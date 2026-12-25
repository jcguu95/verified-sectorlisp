import SlispCompiler.Correctness.FullImageResolvePushKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageResolvePopKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageAssocMemoryBiosEvents
import SlispCompiler.Correctness.FullImageSourceEnvironmentResources

/- Construct the real PUSH329/CALL330/Assoc374/POP333 resolver execution.
No expected execution, return history or global Apply implementation is an input.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_resolve_association_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {key localEnvironment result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : AssemblyLisp.Assoc semantic.eval.data.heap key localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {keyboardCursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (floor : 4100≤512+reserve) (_covered : 4≤reserve)
    (entry : before.bus.machine.arch.ip=329)
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4*misses+11) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4*misses+11) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=334 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨saved,pushEvent,pushRun,pushCpu,pushCore,pushBios,pushArch,savedSI,pushCommon,pushData,pushWords,pushReady,pushQueue,pushCursor,pushIP,pushStub,pushQuiet,pushKeyboard⟩ :=
    fullCompile_resolve_push_keyboard_bios_events (childReserve:=reserve-2) world profiles haltProfile waitProfile compiled pre data stub keyboard
      (by have := pre.room.lower;omega) (by omega) entry quiet.queue quiet.cursor platform quiet.toNativeReady
  have savedSP : saved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [pushArch];rfl
  have savedNumber : (saved.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [savedSP];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have fixed : saved.bus.machine.arch.segments .cs=0x2000 := by
    rw [pushCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨called,callEvents,callRun,callCpu,callCore,callBios,callArch,callIP,callSP,callReturn,callQueue,callCursor,callWorld,callInputs,callCommon0,callData,callBoundary,callWords,callQuiet⟩ :=
    fullImage_native_call_execution_resource_bios_events (childReserve:=reserve-4) false world profiles haltProfile waitProfile compiled pushCommon.toExecutionPre
      (by omega) (by omega) pushData (fullCompile_resolve_call_loaded compiled pushCommon.runtimeWrites)
      pushCommon.codeSegment fixed (by decide) pushIP pushQueue pushCursor (by intro impossible;cases impossible) platform {pushReady with inputs:=rfl}
  have callFrame := native_nearCall_state_frame saved.bus.machine.arch 330 374
  have callDX : called.bus.machine.arch.regs .dx=saved.bus.machine.arch.regs .dx := by
    rw [callArch];exact callFrame.2.2.2.2.1 .dx (by decide)
  have callCommon := callCommon0.toCallPre (callDX.trans pushCommon.environmentWord) pushCommon.environmentBound
  have callKey : called.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key := by
    rw [callArch,callFrame.2.2.2.2.1 .ax (by decide),pushArch]
    exact keyWord
  have callNumber : (called.bus.machine.arch.regs .sp).toNat=(saved.bus.machine.arch.regs .sp).toNat-2 := by
    rw [callSP];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pushCommon.room.lower;omega)
  have callStub : FullImageTeletypeStubLoaded called.bus.machine.arch := by
    have ss : saved.bus.machine.arch.segments .ss=0x7c0 := by
      rw [pushCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
    have wordUpper : (saved.bus.machine.arch.regs .sp-2).toNat+1<32768 := by
      rw [← callSP,callNumber];have := pushCommon.room.upper;omega
    have stored := fullImage_teletype_stub_stack_store pushStub ss wordUpper (333 : Word)
    exact stored.memory_frame (by rw [callArch];rfl)
  have callKeyboard : FullImageKeyboardEnvironment called.bus.machine.arch world keyboardCursor := by
    have ss : saved.bus.machine.arch.segments .ss=0x7c0 := by
      rw [pushCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
    exact (pushKeyboard.boot_word (offset:=saved.bus.machine.arch.regs .sp-2) (value:=333) ss
      (by rw [← callSP,callNumber];have := pushCommon.room.upper;omega)).memory_frame (by rw [callArch];rfl)
  obtain ⟨found,misses,assocEvents,assocRun,assocCore,assocBios,observed,resultWord,resultBound,returnIP,returnSP,assocCommon,assocData,assocWords,assocQuiet,assocMemory⟩ :=
    fullCompile_assoc_enter_return_memory_bios_events world profiles haltProfile waitProfile compiled source callCommon callData callIP
      keyBound callKey (by rw [callNumber,savedNumber];omega) platform {callQuiet with inputs:=rfl}
  have foundIP : found.bus.machine.arch.ip=333 := returnIP.trans callReturn
  have foundSP : found.bus.machine.arch.regs .sp=saved.bus.machine.arch.regs .sp := by
    rw [returnSP,callSP];exact BitVec.sub_add_cancel _ _
  have foundUpper : (found.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [foundSP,savedNumber];omega
  have foundKeyboard := callKeyboard.memory_frame assocMemory
  have foundStub := callStub.memory_frame assocMemory
  have foundSI : SectorLisp.X86.loadWord found.bus.machine.arch .ss (found.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si := by
    rw [assocWords,foundSP]
    exact (callWords _ (by omega) (by rw [savedNumber];omega)).trans savedSI
  obtain ⟨popEvent,popRun,popCore,popBios,popCommon,popData,popWords,popQuiet,popKeyboard⟩ :=
    fullCompile_resolve_pop_keyboard_bios_events world profiles haltProfile waitProfile compiled assocCommon assocData foundKeyboard foundIP foundUpper platform {assocQuiet with inputs:=rfl}
  let final := fullImageFreshPopSiReturned profiles found
  have finalIP : final.bus.machine.arch.ip=334 := by change found.bus.machine.arch.ip+1=334;rw [foundIP];rfl
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    change found.bus.machine.arch.regs .sp+2=before.bus.machine.arch.regs .sp
    rw [foundSP,savedSP];exact BitVec.sub_add_cancel _ _
  have finalSI : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := foundSI
  have finalAX : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := resultWord
  have common := pre.atomic_same_sp_environment popCommon finalSP rfl
  have finalStub : FullImageTeletypeStubLoaded final.bus.machine.arch := foundStub.memory_frame rfl
  have prefixCore : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch called.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans (.succ pushCore (.zero _)) callCore
  have completeCore := fullImageGcArchitectureCore_steps_trans
    (fullImageGcArchitectureCore_steps_trans prefixCore assocCore) (.succ popCore (.zero _))
  have completeBios := SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append pushBios callBios) assocBios) popBios
  have count : 2+(4*misses+8)+1=4*misses+11 := by omega
  rw [count] at completeCore completeBios
  have ready := ((pushQuiet.toNativeReady.trans callQuiet.toNativeReady).trans assocQuiet.toNativeReady).trans popQuiet.toNativeReady
  refine ⟨final,misses,_,RunControl.steps_trans (RunControl.steps_trans (.next pushRun (.refl _)) callRun)
    (RunControl.steps_trans assocRun (.next popRun (.refl _))),completeCore,completeBios,finalIP,finalAX,resultBound,finalSI,finalSP,common,popData,finalStub,?_,ready.fresh popQuiet.queue popQuiet.cursor,popKeyboard⟩
  intro offset above bounded
  exact (popWords offset).trans ((assocWords offset).trans ((callWords offset (by rw [savedNumber];omega) bounded).trans (pushWords offset above bounded)))
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_resolve_association_keyboard_bios_events
