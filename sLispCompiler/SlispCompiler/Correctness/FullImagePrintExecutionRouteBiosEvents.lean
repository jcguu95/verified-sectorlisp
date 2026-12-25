import SlispCompiler.Correctness.FullImagePrintPatchExecutionResources
import SlispCompiler.Correctness.FullImagePrintGuard3ExecutionCpuEvents
import SlispCompiler.Correctness.FullImagePrintNativeTestExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintSignRouteExecutionBiosEvents

/- Complete native PRINT routing after actual PutChar XCHG/RET.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_execution_route_bios_events
    (world : SectorLisp.X86.BiosWorld) (testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (entry : before.bus.machine.arch.ip=170)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final events,
      lookupLabel image.labels 10=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (5+(if decide (32768≤(before.bus.machine.arch.regs .si).toNat) then 2 else 3))
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (5+(if decide (32768≤(before.bus.machine.arch.regs .si).toNat) then 2 else 3))
        before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (5+(if decide (32768≤(before.bus.machine.arch.regs .si).toNat) then 2 else 3))
        before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if decide (32768≤(before.bus.machine.arch.regs .si).toNat) then 122 else 174) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨target,patched,events1,found,run1,cpu1,core1,bios1,pre1,data1,ip1,quiet1,frame1⟩ :=
    fullCompile_print_patch_common_cpu_events_execution_resources world profiles haltProfile waitProfile compiled pre data entry platform quiet
  obtain ⟨guarded,events2,run2,cpu2,pre2,data2,ip2,regs2,segments2,memory2,words2,quiet2⟩ :=
    fullCompile_print_guard3_cpu_events_execution_resources profiles haltProfile waitProfile compiled pre1 data1 nativeReserve found ip1
      platform {quiet1 with inputs:=rfl}
  obtain ⟨tested,event3,run3,cpu3,core3,bios3,arch3,ip3,sign3,regs3,pre3,data3,words3,ready3,queue3,next3⟩ :=
    fullCompile_print_native_test_bios_events_execution_resources world testAuxiliary profiles haltProfile waitProfile compiled pre2 data2 found ip2
      platform {quiet2 with inputs:=rfl}
  have parity : (target+12)%2=(target+14)%2 := by omega
  have branchQueue : tested.bus.machine.prefetch.bytes=if (target+14)%2=0 then [] else [0x78] := by
    rw [queue3,parity]
  have branchNext : tested.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if (target+14)%2=0 then 14 else 15)) := by
    rw [next3,parity]
  obtain ⟨final,events4,run4,cpu4,core4,bios4,ip4,regs4,segments4,memory4,flags4,pre4,data4,words4,quiet4⟩ :=
    fullCompile_print_sign_route_bios_events_execution_resources world profiles haltProfile waitProfile compiled pre3 data3 found ip3
      branchQueue branchNext platform {ready3 with inputs:=rfl}
  have si : guarded.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si :=
    (congrFun regs2 .si).trans (congrFun frame1.regs .si)
  have sign : tested.bus.machine.arch.flags.sign=decide (32768≤(before.bus.machine.arch.regs .si).toNat) := by
    rw [sign3,si]
  have prefixSteps : SectorLisp.X86.RuntimeCore.Steps 5 before.bus.machine.arch tested.bus.machine.arch :=
    fullImageConsCpu_steps_trans cpu1 (fullImageConsCpu_steps_trans cpu2 (.succ cpu3 (.zero _)))
  have cpu := fullImageConsCpu_steps_trans prefixSteps cpu4
  rw [sign] at cpu ip4
  have memory3 : tested.bus.machine.arch.memory=guarded.bus.machine.arch.memory := by rw [arch3];rfl
  have segments3 : tested.bus.machine.arch.segments=guarded.bus.machine.arch.segments := by rw [arch3];rfl
  have words1 (offset : Word) : SectorLisp.X86.loadWord patched.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [frame1.memory,frame1.segments]
  exact ⟨target,final,_,found,RunControl.steps_trans run1 (RunControl.steps_trans run2 (RunControl.steps_trans (.next run3 (.refl _)) run4)),
    cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,ip4,
    regs4.trans (regs3.trans (regs2.trans frame1.regs)),segments4.trans (segments3.trans (segments2.trans frame1.segments)),
    memory4.trans (memory3.trans (memory2.trans frame1.memory)),pre4,data4,
    fun offset => (words4 offset).trans ((words3 offset).trans ((words2 offset).trans (words1 offset))),
    {quiet4 with inputs:=quiet4.inputs.trans (ready3.inputs.trans (quiet2.inputs.trans quiet1.inputs))}⟩

end SlispCompiler.Correctness
