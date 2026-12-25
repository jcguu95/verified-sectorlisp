import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
import SlispCompiler.Correctness.FullImagePrintRuntimeCallExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePutCharacterKeyboardEvents

/- Actual CALL167, all-byte BIOS character service and saved170 return.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_character_queued_call_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit (reserve+2))
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=167) (floor : 3590≤reserve)
    (queueBefore : before.bus.machine.prefetch.bytes=[0xe8]) (cursorBefore : before.bus.machine.prefetch.nextOffset=168)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 14 else 8)
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 14 else 8)
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=170 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor := by
  obtain ⟨called,events1,run1,cpu1,core1,bios1,arch1,ip1,sp1,saved1,queue1,cursor1,world1,inputs1,pre1,data1,boundary1,words1,quiet1,stub1⟩ :=
    fullCompile_print_runtime_call_stub_execution_resource_bios_events (childReserve:=reserve) .character true world profiles haltProfile waitProfile
      compiled pre (by omega) (by omega) stub data entry queueBefore cursorBefore (by intro _;decide) platform quiet
  have frame := native_nearCall_state_frame before.bus.machine.arch 167 149
  have regs1 (reg : SectorLisp.X86.Reg) (different : reg≠.sp) : called.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch1];exact frame.2.2.2.2.1 reg different
  have segments1 : called.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch1];exact frame.2.2.1
  have al1 : SectorLisp.X86.readByteReg called.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    change BitVec.ofNat 8 ((called.bus.machine.arch.regs .ax).toNat/1)=BitVec.ofNat 8 ((before.bus.machine.arch.regs .ax).toNat/1)
    rw [regs1 .ax (by decide)]
  have context1 : fullImagePrintContext called.bus.machine.arch=fullImagePrintContext before.bus.machine.arch := by
    change (⟨BitVec.ofNat 8 ((called.bus.machine.arch.regs .bx).toNat/256),
      BitVec.ofNat 8 ((called.bus.machine.arch.regs .bx).toNat/1)⟩ : AssemblyPrinter.PrintContext)=
      ⟨BitVec.ofNat 8 ((before.bus.machine.arch.regs .bx).toNat/256),
      BitVec.ofNat 8 ((before.bus.machine.arch.regs .bx).toNat/1)⟩
    rw [regs1 .bx (by decide)]
  have decrement : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp1];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have upper : (called.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [decrement];have := pre.room.lower;have := pre.room.upper;omega
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have keyboard1 : FullImageKeyboardEnvironment called.bus.machine.arch world keyboardCursor := by
    have raw := keyboard.raw_call (target:=164) (rawTarget:=149) ss lower
    apply raw.memory_frame
    rw [arch1]
    change SectorLisp.X86.write16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp-2)) 170 =
      SectorLisp.X86.write16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp-2))
        (before.bus.machine.arch.ip+3)
    rw [entry];rfl
  obtain ⟨final,events2,run2,core2,bios2,ip2,sp2,pair2,regs2,segments2,pre2,data2,stub2,words2,quiet2,keyboard2⟩ :=
    fullCompile_put_character_keyboard_events world auxiliary profiles haltProfile waitProfile compiled pre1 data1 stub1 keyboard1 ip1 upper floor platform {quiet1 with inputs:=rfl}
  have bios : SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 14 else 8)
      before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
      ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
    rw [al1,context1] at bios2
    have combined := SectorLisp.X86.bios_execution_append bios1 bios2
    by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
    · simpa only [ite_eq_left cr,List.nil_append] using combined
    · simpa only [ite_eq_right cr,List.nil_append] using combined
  refine ⟨final,_,RunControl.steps_trans run1 run2,SectorLisp.X86.bios_execution_steps bios,bios,?_,?_,?_,?_,
    segments2.trans segments1,pre2,data2,stub2,?_,{quiet2 with inputs:=quiet2.inputs.trans quiet1.inputs},
    ⟨keyboard2.queue,keyboard2.code,keyboard2.vector,keyboard2.stub⟩⟩
  · exact ip2.trans saved1
  · rw [sp2,sp1];exact BitVec.sub_add_cancel _ _
  · rw [pair2,al1,regs1 .ax (by decide),regs1 .dx (by decide)]
  · intro reg ax dx sp;exact (regs2 reg ax dx sp).trans (regs1 reg sp)
  · intro offset above bounded
    exact (words2 offset (by rw [decrement];omega) bounded).trans (words1 offset above bounded)
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_print_character_queued_call_keyboard_events
