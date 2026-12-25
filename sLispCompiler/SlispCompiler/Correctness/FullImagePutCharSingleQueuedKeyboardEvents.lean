import SlispCompiler.Correctness.FullImagePrintKeyboardFirmware
import SlispCompiler.Correctness.FullImagePutCharRequestQueuedExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePutCharInterruptReturnExecutionEvents
import SlispCompiler.Correctness.FullImagePutCharReturnExecutionBiosEvents

/- Genuine non-CR PutChar from149 through the actual BIOS and saved caller.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_single_queued_keyboard_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=149)
    (notCr : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠BitVec.ofNat 8 13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768) (floor : 3590≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      final.bus.machine.arch.regs .dx=(SectorLisp.X86.putCharRequestState before.bus.machine.arch).regs .ax ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor := by
  obtain ⟨requested,event1,run1,cpu1,core1,bios1,arch1,ip1,ah1,al1,request1,regs1,segments1,memory1,flags1,pre1,data1,words1,queue1,cursor1,ready1⟩ :=
    fullCompile_put_char_request_queued_execution_resources queued world profiles haltProfile waitProfile compiled pre data entry platform queue cursor quiet
  have stub1 := stub.memory_frame memory1
  obtain ⟨serviced,events2,run2,count2,core2,bios2,arch2,ip2,regs2,segments2,flags2,pre2,data2,words2,quiet2,stub2⟩ :=
    fullCompile_put_char_interrupt_return_events_execution_resources world profiles haltProfile waitProfile compiled pre1 data1 stub1 ip1 ah1 floor platform
      {ready1 with inputs:=rfl} queue1 cursor1
  have keyboard2 : FullImageKeyboardEnvironment serviced.bus.machine.arch
      {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]} keyboardCursor := by
    rw [arch2,←request1]
    exact fullCompile_print_teletype_keyboard compiled pre1 (by omega) (keyboard.memory_frame memory1)
  have al2 : SectorLisp.X86.readByteReg serviced.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    unfold SectorLisp.X86.readByteReg;rw [regs2];exact al1
  have sp2 : serviced.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := (congrFun regs2 .sp).trans (regs1 .sp (by decide))
  have upper2 : (serviced.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp2];exact upper
  let after : SectorLisp.X86.BiosWorld := {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
  obtain ⟨final,events3,run3,cpu3,core3,bios3,arch3,ip3,sp3,ax3,dx3,regs3,memory3,segments3,pre3,data3,words3,quiet3⟩ :=
    fullCompile_put_char_return_bios_events_execution_resources after profiles haltProfile waitProfile compiled pre2 data2 ip2
      (by rw [al2];exact notCr) upper2 platform {quiet2 with inputs:=rfl}
  have bios : SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world after
      [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] := by
    rw [request1] at bios2
    have composed := SectorLisp.X86.bios_execution_append (.cpu cpu1 bios2) bios3
    simpa only [List.append_nil] using composed
  have caller (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [words3]
    have sp1 : requested.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs1 .sp (by decide)
    exact (words2 offset (by rw [sp1];exact above) bound).trans (words1 offset)
  refine ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) (RunControl.steps_trans run2 run3),
    SectorLisp.X86.bios_execution_steps bios,bios,?_,?_,?_,?_,?_,segments3.trans (segments2.trans segments1),
    pre3,data3,stub2.memory_frame memory3,caller,{quiet3 with inputs:=quiet3.inputs.trans (quiet2.inputs.trans ready1.inputs)},keyboard2.memory_frame memory3⟩
  · rw [ip3,sp2]
    exact (words2 _ (by rw [regs1 .sp (by decide)];exact Nat.le_refl _) (by omega)).trans (words1 _)
  · rw [sp3,sp2]
  · rw [ax3,regs2];exact regs1 .dx (by decide)
  · rw [dx3,regs2,arch1]
  · intro reg ax dx sp;exact (regs3 reg ax dx sp).trans ((congrFun regs2 reg).trans (regs1 reg ax))
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_put_char_single_queued_keyboard_events
