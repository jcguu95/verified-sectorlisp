import SlispCompiler.Correctness.FullImagePrintCellPrefixKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintRuntimeCallKeyboardEvents

/- Genuine recursive cell head CALL128, with the actual saved tail and131 return.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_call_keyboard_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=124)
    (covered : 4+childReserve≤reserve) (floor : 3584≤childReserve)
    (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=167 ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .sp=(before.bus.machine.arch.regs .sp-2)-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=131 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,events0,run0,core0,bios0,ip0,si0,sp0,regs0,tail0,pre0,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_print_cell_prefix_keyboard_events (childReserve:=2+childReserve)
      world profiles haltProfile waitProfile compiled pre keyboard stub data entry (by omega) dataLower cell pointerWord platform quiet
  obtain ⟨final,events1,run1,cpu1,core1,bios1,arch1,ip1,sp1,saved1,queue1,cursor1,world1,inputs1,pre1,data1,boundary1,words1,quiet1,stub1,keyboard1⟩ :=
    fullCompile_print_runtime_call_keyboard_events (childReserve:=childReserve)
      .head false world profiles haltProfile waitProfile compiled pre0 (by omega) (by omega)
      keyboard0 stub0 data0 ip0 quiet0.queue (quiet0.cursor.trans ip0) (by intro impossible;cases impossible)
      platform ({quiet0 with inputs:=rfl} : FullImageGcRecursiveEventQuiet middle middle).toNativeReady
  have regs1 (reg : SectorLisp.X86.Reg) (different : reg≠.sp) :
      final.bus.machine.arch.regs reg=middle.bus.machine.arch.regs reg := by
    rw [arch1];exact (native_nearCall_state_frame middle.bus.machine.arch 128 167).2.2.2.2.1 reg different
  have decrement : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp0];exact SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have tailBound : (middle.bus.machine.arch.regs .sp).toNat+1<32768 := pre0.room.upper
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa only [List.nil_append] using SectorLisp.X86.bios_execution_append bios0 bios1
  refine ⟨final,_,RunControl.steps_trans run0 run1,SectorLisp.X86.bios_execution_steps bios,bios,ip1,
    (regs1 .si (by decide)).trans si0,by rw [sp1,sp0],
    fun reg notSi notSp => (regs1 reg notSp).trans (regs0 reg notSi notSp),saved1,?_,pre1,data1,stub1,?_,
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},keyboard1⟩
  · rw [sp1,BitVec.sub_add_cancel];exact (words1 _ (Nat.le_refl _) tailBound).trans tail0
  · intro offset above bounded
    exact (words1 offset (by rw [decrement];omega) bounded).trans (words0 offset above bounded)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_call_keyboard_events
