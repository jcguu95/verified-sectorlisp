import SlispCompiler.Correctness.FullImageFreshPushAxSourceEvents
import SlispCompiler.Correctness.FullImageRegisterPushUpperWord
import SlispCompiler.Correctness.FullImageListRecursiveCallSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Actual298 PUSH AX and naturally queued299 CALL288: saved head and302
   return coexist in real stack RAM. Aided by Muse Spark and Codex. -/
theorem fullCompile_list_tail_call_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 4+childReserve≤reserve) (entry : before.bus.machine.arch.ip=298)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=288 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=302 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .ax ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_listRecursiveCall_originalWindow compiled pre.runtimeWrites
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x50 := by
    rw [pre.codeSegment,entry];exact (window 3 (by decide)).trans (by decide)
  have nextOpcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (298+1)))=0xe8 := by
    rw [pre.codeSegment];exact (window 4 (by decide)).trans (by decide)
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushArch,pushIp,pushSp,pushRegs,pushSegments,pushFlags,
    headSaved,pushPre,pushKeyboard,pushWords,pushQueue,pushCursor,pushReady⟩ :=
    fullImage_fresh_push_ax_source_events world profiles haltProfile waitProfile compiled pre keyboard
      (childReserve:=2+childReserve) (by omega) (by decide) entry opcode nextOpcode platform quiet
  have literal := fullCompile_list_recursive_call_literal compiled pushPre.runtimeWrites
    (site:=299) (callee:=288) (Or.inr ⟨rfl,rfl⟩)
  have fixed : pushed.bus.machine.arch.segments .cs=0x2000 := by
    rw [pushPre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,callEvents,callRun,callCpu,callCore,callBios,callArch,callIp,callSp,returnSaved,
    callQueue,callCursor,callWorld,callInputs,callPre,callWords,callQuiet⟩ :=
    fullImage_native_call_live_execution_resource_bios_events true world profiles haltProfile waitProfile compiled pushPre
      (childReserve:=childReserve) (by omega) literal pushPre.codeSegment fixed (by decide) pushIp pushQueue pushCursor (by intro _;decide)
      platform {pushReady with inputs:=rfl}
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds := pre.representation.runtime.evaluation.heap.ds
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have callSS : pushed.bus.machine.arch.segments .ss=0x7c0 := by rw [pushSegments];exact ss
  have callLower : 2≤(pushed.bus.machine.arch.regs .sp).toNat := by have := pushPre.room.lower;omega
  have headSlot : final.bus.machine.arch.regs .sp+2=pushed.bus.machine.arch.regs .sp := by
    rw [callSp];exact BitVec.sub_add_cancel _ _
  have finalHead : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .ax := by
    rw [headSlot];exact (callWords _ (Nat.le_refl _) pushPre.room.upper).trans headSaved
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by
    rw [callSp,pushSp];change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2)-BitVec.ofNat 16 2=_
    rw [BitVec.sub_sub];rfl
  have offset := SectorLisp.X86.word_decrement_toNat (pushed.bus.machine.arch.regs .sp) 2 callLower
  have storedKeyboard := pushKeyboard.boot_word (offset:=pushed.bus.machine.arch.regs .sp-2) (value:=(302 : Word)) callSS
    (by change (pushed.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1<65536;rw [offset];have := pushPre.room.upper;omega)
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor :=
    storedKeyboard.memory_frame (by rw [callArch];rfl)
  have identity : FullImageKeyboardMemoryFrame pushed.bus.machine.arch pushed.bus.machine.arch := ⟨rfl,fun _ _ _ => rfl⟩
  have frame := identity.source_call callArch callSS callLower rfl
  have pushBuffer : SectorLisp.X86.loadWord pushed.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    rw [pushArch];exact fullImage_register_push_upper_word .ax (by decide) ss ds lower pre.room.upper (by decide) (by decide)
  have pushBoundary : SectorLisp.X86.loadWord pushed.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    rw [pushArch];exact fullImage_register_push_upper_word .ax (by decide) ss ds lower pre.room.upper (by decide) (by decide)
  have callRegs := (native_nearCall_state_frame pushed.bus.machine.arch 299 288).2.2.2.2.1
  have registers : ∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    intro reg different;rw [callArch];exact (callRegs reg different).trans (pushRegs reg different)
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    have pushedAbove : (pushed.bus.machine.arch.regs .sp).toNat≤offset.toNat := by
      rw [pushSp];change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat≤offset.toNat
      rw [SectorLisp.X86.word_decrement_toNat _ 2 lower];omega
    exact (callWords offset pushedAbove bound).trans (pushWords offset above bound)
  have bios := SectorLisp.X86.bios_execution_append pushBios callBios
  simp only [List.append_nil] at bios
  exact ⟨final,pushEvent::callEvents,.next pushRun callRun,SectorLisp.X86.bios_execution_steps bios,bios,
    callIp,finalSp,returnSaved,finalHead,registers,by rw [callArch];exact pushFlags,
    callPre,finalKeyboard,(frame.buffer_word pushPre).trans pushBuffer,(frame.stack_boundary_word pushPre).trans pushBoundary,
    words,{callQuiet with inputs:=callQuiet.inputs.trans pushReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_tail_call_source_events
