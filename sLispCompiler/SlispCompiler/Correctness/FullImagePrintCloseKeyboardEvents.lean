import SlispCompiler.Correctness.FullImagePrintMoveAlExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintXorAlExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePutCharSingleQueuedBoundaryKeyboardEvents
import SlispCompiler.Correctness.FullImagePutCharacterExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintNameSuffixBiosEvents

/- Actual MOV145, queued XOR147 and queued PutChar149 close and return.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_close_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=145)
    (floor : 3590≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 9 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[⟨41,0,2⟩]}
        [.teletype ⟨41,0,2⟩] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.printRegistersOf final.bus.machine.arch=AssemblyPrinter.putCharacter (SectorLisp.X86.printRegistersOf before.bus.machine.arch) 41 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with teletype:=world.teletype++[⟨41,0,2⟩]} keyboardCursor := by
  obtain ⟨moved,event1,run1,cpu1,core1,bios1,arch1,ip1,regs1,ax1,memory1,segments1,flags1,pre1,data1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_print_move_al_execution_bios_events world profiles haltProfile waitProfile compiled pre data
      (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) entry platform quiet
  have at147 : moved.bus.machine.arch.ip=147 := ip1.trans rfl
  have al1 : SectorLisp.X86.readByteReg moved.bus.machine.arch .al=46 := by
    rw [arch1];change SectorLisp.X86.readByteReg (SectorLisp.X86.writeByteReg before.bus.machine.arch .al 46) .al=46
    exact SectorLisp.X86.readByteReg_write_same before.bus.machine.arch .al 46
  obtain ⟨xored,event2,run2,cpu2,core2,bios2,arch2,ip2,al2,ah2,regs2,memory2,segments2,pre2,data2,words2,ready2,queue2,cursor2⟩ :=
    fullCompile_print_xor_al_execution_bios_events true world auxiliary profiles haltProfile waitProfile compiled pre1 data1 at147
      queue1 cursor1 platform {ready1 with inputs:=rfl}
  have close : SectorLisp.X86.readByteReg xored.bus.machine.arch .al=41 := by rw [al2,al1];rfl
  have sp : xored.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [regs2 .sp (by decide),regs1];rfl
  have dx : xored.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx := by rw [regs2 .dx (by decide),regs1];rfl
  obtain ⟨final,events3,run3,core3,bios3,ip3,sp3,ax3,dx3,regs3,segments3,pre3,data3,stub3,words3,quiet3,keyboard3⟩ :=
    fullCompile_put_char_single_queued_boundary_keyboard_events true world profiles haltProfile waitProfile compiled pre2 data2
      ((stub.memory_frame memory1).memory_frame memory2) ((keyboard.memory_frame memory1).memory_frame memory2) ip2 (by rw [close];decide) floor platform queue2 cursor2
      {ready2 with inputs:=rfl}
  have request : SectorLisp.X86.teletypeRequest xored.bus.machine.arch=⟨41,0,2⟩ := by
    change (⟨SectorLisp.X86.readByteReg xored.bus.machine.arch .al,(fullImagePrintContext xored.bus.machine.arch).page,
      (fullImagePrintContext xored.bus.machine.arch).color⟩ : SectorLisp.X86.TeletypeRequest)=⟨41,0,2⟩
    rw [close,fullImage_print_context_execution pre2]
  have bios := SectorLisp.X86.bios_execution_append (.cpu cpu1 bios2) bios3
  rw [request] at bios
  have pair : SectorLisp.X86.printRegistersOf final.bus.machine.arch=
      AssemblyPrinter.putCharacter (SectorLisp.X86.printRegistersOf before.bus.machine.arch) 41 := by
    unfold SectorLisp.X86.printRegistersOf
    rw [ax3,dx3,fullImage_put_char_request_ax_word,close,dx]
    rfl
  have caller (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words3 offset (by rw [sp];exact above) bound).trans ((words2 offset).trans (words1 offset))
  exact ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) (RunControl.steps_trans (.next run2 (.refl _)) run3),
    .succ core1 (.succ core2 core3),by simpa only [List.nil_append] using bios,
    by rw [ip3,sp];exact (words2 _).trans (words1 _),by rw [sp3,sp],pair,
    fun reg ax dx sp => (regs3 reg ax dx sp).trans ((regs2 reg ax).trans (by rw [regs1];exact SectorLisp.X86.writeByteReg_other_word _ .al _ reg ax)),
    segments3.trans (segments2.trans segments1),pre3,data3,stub3,caller,
    {quiet3 with inputs:=quiet3.inputs.trans (ready2.inputs.trans ready1.inputs)},⟨keyboard3.queue,keyboard3.code,keyboard3.vector,keyboard3.stub⟩⟩
end SlispCompiler.Correctness
