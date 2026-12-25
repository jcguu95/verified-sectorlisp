import SlispCompiler.Correctness.FullImagePrintMoveAlExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintTailPopExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintTailTestExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintTailRouteExecutionBiosEvents

/- Complete actual131 MOV,133 queued POP,134 TEST and136/138 tail dispatch.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_tail_dispatch_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=131)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (fullImagePrintTailTarget (SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 32 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨moved,event1,run1,cpu1,core1,bios1,arch1,ip1,regs1,ax1,memory1,segments1,flags1,pre1,data1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_print_move_al_execution_bios_events world profiles haltProfile waitProfile compiled pre data
      (Or.inl ⟨rfl,rfl,rfl⟩) entry platform quiet
  have sp1 : moved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [regs1];rfl
  obtain ⟨popped,event2,run2,cpu2,core2,bios2,arch2,ip2,si2,sp2,regs2,memory2,segments2,flags2,pre2,data2,words2,ready2,queue2,cursor2⟩ :=
    fullCompile_print_tail_pop_execution_bios_events world profiles haltProfile waitProfile compiled pre1 data1 (ip1.trans rfl)
      queue1 cursor1 (by rw [sp1];exact upper) platform {ready1 with inputs:=rfl}
  obtain ⟨tested,event3,run3,cpu3,core3,bios3,arch3,ip3,sign3,zero3,regs3,memory3,segments3,pre3,data3,words3,ready3,queue3,cursor3⟩ :=
    fullCompile_print_tail_test_execution_bios_events world auxiliary profiles haltProfile waitProfile compiled pre2 data2 ip2 platform
      {(ready2.fresh queue2 (cursor2.trans ip2.symm)) with inputs:=rfl}
  obtain ⟨count,final,events4,run4,core4,bios4,ip4,regs4,memory4,segments4,flags4,pre4,data4,words4,quiet4⟩ :=
    fullCompile_print_tail_route_execution_bios_events world profiles haltProfile waitProfile compiled pre3 data3 ip3
      (by rw [regs3];exact sign3) (by rw [regs3];exact zero3) platform
      {(ready3.fresh queue3 (cursor3.trans ip3.symm)) with inputs:=rfl}
  have tail : tested.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [regs3,si2,sp1];exact words1 _
  have si : final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [regs4];exact tail
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [regs4,regs3,sp2,sp1]
  have ax : final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 32 := by
    rw [regs4,regs3,regs2 .ax (by decide) (by decide)];exact ax1
  exact ⟨count+1+1+1,final,_,RunControl.steps_trans (.next run1 (.refl _))
    (RunControl.steps_trans (.next run2 (.refl _)) (RunControl.steps_trans (.next run3 (.refl _)) run4)),
    .succ core1 (.succ core2 (.succ core3 core4)),.cpu cpu1 (.cpu cpu2 (.cpu cpu3 bios4)),
    by rw [ip4,tail],si,sp,ax,
    fun reg ax si sp => (congrFun regs4 reg).trans ((congrFun regs3 reg).trans ((regs2 reg si sp).trans
      (by rw [regs1];exact SectorLisp.X86.writeByteReg_other_word _ .al _ reg ax))),
    memory4.trans (memory3.trans (memory2.trans memory1)),segments4.trans (segments3.trans (segments2.trans segments1)),pre4,data4,
    fun offset => (words4 offset).trans ((words3 offset).trans ((words2 offset).trans (words1 offset))),
    {quiet4 with inputs:=quiet4.inputs.trans (ready3.inputs.trans (ready2.inputs.trans ready1.inputs))}⟩
end SlispCompiler.Correctness
