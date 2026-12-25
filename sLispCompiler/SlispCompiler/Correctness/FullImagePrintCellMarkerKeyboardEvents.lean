import SlispCompiler.Correctness.FullImagePrintCellCallKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintCharacterFreshCallKeyboardEvents

/- Actual recursive cell marker output, with saved head return and tail.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_marker_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=124)
    (covered : 6+childReserve≤reserve) (floor : 3590≤childReserve)
    (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 17 else 11)
        before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
        ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=170 ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .sp=(before.bus.machine.arch.regs .sp-2)-2 ∧
      (⟨final.bus.machine.arch.regs .ax,final.bus.machine.arch.regs .dx⟩ : AssemblyPrinter.PrintRegisters)=
        AssemblyPrinter.putCharacter ⟨before.bus.machine.arch.regs .ax,before.bus.machine.arch.regs .dx⟩ (SectorLisp.X86.readByteReg before.bus.machine.arch .al) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=131 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (childReserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch
        {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)} keyboardCursor := by
  obtain ⟨called,events0,run0,core0,bios0,ip0,si0,sp0,regs0,saved0,tail0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_cell_call_keyboard_events (childReserve:=childReserve+2)
      world profiles haltProfile waitProfile compiled pre keyboard stub data entry (by omega) (by omega) dataLower cell pointerWord platform quiet
  obtain ⟨final,events1,run1,core1,bios1,ip1,sp1,pair1,regs1,segments1,pre1,data1,stub1,words1,quiet1,keyboard1⟩ :=
    fullCompile_print_character_fresh_call_keyboard_events world auxiliary profiles haltProfile waitProfile
      compiled pre0 data0 stub0 keyboard0 ip0 floor platform {quiet0 with inputs:=rfl}
  have al0 : SectorLisp.X86.readByteReg called.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    change BitVec.ofNat 8 ((called.bus.machine.arch.regs .ax).toNat/1)=BitVec.ofNat 8 ((before.bus.machine.arch.regs .ax).toNat/1)
    rw [regs0 .ax (by decide) (by decide)]
  have context0 : fullImagePrintContext called.bus.machine.arch=fullImagePrintContext before.bus.machine.arch := by
    change (⟨BitVec.ofNat 8 ((called.bus.machine.arch.regs .bx).toNat/256),BitVec.ofNat 8 ((called.bus.machine.arch.regs .bx).toNat/1)⟩ : AssemblyPrinter.PrintContext)=_
    rw [regs0 .bx (by decide) (by decide)];rfl
  have firstDecrement : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have secondDecrement : ((before.bus.machine.arch.regs .sp-2)-2).toNat=(before.bus.machine.arch.regs .sp-2).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by rw [firstDecrement];omega)
  have decrement : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [sp0,secondDecrement,firstDecrement];omega
  have tailOffset : (called.bus.machine.arch.regs .sp+2).toNat=(called.bus.machine.arch.regs .sp).toNat+2 := by
    rw [BitVec.toNat_add]
    change ((called.bus.machine.arch.regs .sp).toNat+2)%65536=(called.bus.machine.arch.regs .sp).toNat+2
    apply Nat.mod_eq_of_lt
    have := pre.room.upper
    rw [decrement];omega
  have bios : SectorLisp.X86.BiosExecution (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13 then 17 else 11)
      before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)}
      ((AssemblyPrinter.characterRequests (fullImagePrintContext before.bus.machine.arch) (SectorLisp.X86.readByteReg before.bus.machine.arch .al)).map SectorLisp.X86.BiosEvent.teletype) := by
    rw [al0,context0] at bios1
    have combined := SectorLisp.X86.bios_execution_append bios0 bios1
    by_cases cr : SectorLisp.X86.readByteReg before.bus.machine.arch .al=BitVec.ofNat 8 13
    · simpa only [ite_eq_left cr,List.nil_append] using combined
    · simpa only [ite_eq_right cr,List.nil_append] using combined
  refine ⟨final,_,RunControl.steps_trans run0 run1,bios,ip1,(regs1 .si (by decide) (by decide) (by decide)).trans si0,
    sp1.trans sp0,?_,fun reg ax dx si sp => (regs1 reg ax dx sp).trans (regs0 reg si sp),?_,?_,pre1,data1,stub1,?_,
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},⟨keyboard1.queue,keyboard1.code,keyboard1.vector,keyboard1.stub⟩⟩
  · rw [pair1,al0,regs0 .ax (by decide) (by decide),regs0 .dx (by decide) (by decide)]
  · rw [sp1];exact (words1 _ (Nat.le_refl _) pre0.room.upper).trans saved0
  · rw [sp1];exact (words1 _ (by rw [tailOffset];omega) (by rw [tailOffset,decrement];have := pre.room.upper;omega)).trans tail0
  · intro offset above bounded
    exact (words1 offset (by rw [decrement];omega) bounded).trans (words0 offset above bounded)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_marker_keyboard_events
