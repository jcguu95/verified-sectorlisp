import SlispCompiler.Correctness.FullImagePrintAtomBranchBiosEvents
import SectorLisp.X86.PrintCharacterBios

/- Genuine LODSB174/TEST175/JNE177 from arbitrary current data RAM.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_atom_iteration_registers_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=174)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)==0 then 179 else 167) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+1 ∧
      final.bus.machine.arch.flags.zero=(before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)==0) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)==0 then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)==0 then 180 else 167) ∧
      final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) (before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)) := by
  obtain ⟨loadedState,event1,run1,cpu1,core1,bios1,arch1,ip1,al1,si1,regs1,memory1,segments1,flags1,pre1,data1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_print_atom_load_bios_events world profiles haltProfile waitProfile compiled pre data entry platform quiet
  obtain ⟨testedState,event2,run2,cpu2,core2,bios2,arch2,ip2,zero2,regs2,memory2,segments2,pre2,data2,words2,ready2,queue2,cursor2⟩ :=
    fullCompile_print_atom_test_bios_events world auxiliary profiles haltProfile waitProfile compiled pre1 data1 ip1 queue1 cursor1 platform {ready1 with inputs:=rfl}
  obtain ⟨final,event3,run3,cpu3,core3,bios3,ip3,regs3,segments3,memory3,flags3,pre3,data3,words3,ready3,queue3,cursor3⟩ :=
    fullCompile_print_atom_branch_bios_events world profiles haltProfile waitProfile compiled pre2 data2 ip2 queue2 cursor2 platform {ready2 with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ cpu1 (.succ cpu2 (.succ cpu3 (.zero _)))
  have byteRegs : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg loadedState.bus.machine.arch .al := by
    unfold SectorLisp.X86.readByteReg;rw [regs3,regs2]
  have zero : final.bus.machine.arch.flags.zero=(before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)==0) := by
    rw [flags3,zero2,al1]
  have ax : final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) (before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch)) := by
    rw [regs3,regs2,arch1]
    change (SectorLisp.X86.writeByteReg before.bus.machine.arch .al (before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch))).regs .ax=_
    exact SectorLisp.X86.print_replace_low _ _
  exact ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) (RunControl.steps_trans (.next run2 (.refl _)) (.next run3 (.refl _))),
    cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,
    by rw [ip3,zero2,al1],byteRegs.trans al1,by rw [regs3,regs2];exact si1,zero,
    fun reg ax si => (congrFun regs3 reg).trans ((congrFun regs2 reg).trans (regs1 reg ax si)),
    memory3.trans (memory2.trans memory1),segments3.trans (segments2.trans segments1),pre3,data3,
    fun offset => (words3 offset).trans ((words2 offset).trans (words1 offset)),ready1.trans (ready2.trans ready3),
    by rw [queue3,zero2,al1],by rw [cursor3,zero2,al1],ax⟩
end SlispCompiler.Correctness
