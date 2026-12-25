import SlispCompiler.Correctness.FullImagePrintCellPushKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintCellHeadExecutionBiosEvents

/- Genuine recursive PRINT124 PUSH/head-read prefix under current resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_prefix_keyboard_events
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
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=128 ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
        final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,event0,run0,cpu0,core0,bios0,ip0,sp0,regs0,saved0,pre0,data0,words0,quiet0,stub0,keyboard0⟩ :=
    fullCompile_print_cell_push_keyboard_events world profiles haltProfile waitProfile
      compiled pre keyboard stub data entry covered dataLower cell pointerWord platform quiet
  have middlePointer : middle.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer :=
    (regs0 .si (by decide)).trans pointerWord
  obtain ⟨final,event1,run1,cpu1,core1,bios1,ip1,si1,regs1,memory1,segments1,flags1,pre1,data1,words1,quiet1⟩ :=
    fullCompile_print_cell_head_execution_bios_events world profiles haltProfile waitProfile
      compiled pre0 data0 ip0 cell middlePointer platform {quiet0 with inputs:=rfl}
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa only [List.nil_append] using SectorLisp.X86.bios_execution_append bios0 bios1
  exact ⟨final,_,.next run0 (.next run1 (.refl _)),SectorLisp.X86.bios_execution_steps bios,bios,ip1,si1,
    (regs1 .sp (by decide)).trans sp0,
    fun reg notSi notSp => (regs1 reg notSi).trans (regs0 reg notSp),
    by rw [regs1 .sp (by decide)];exact (words1 _).trans saved0,
    pre1,data1,stub0.memory_frame memory1,
    fun offset above bounded => (words1 offset).trans (words0 offset above bounded),
    {quiet1 with inputs:=quiet1.inputs.trans quiet0.inputs},keyboard0.memory_frame memory1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_prefix_keyboard_events
