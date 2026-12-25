import SlispCompiler.Correctness.FullImagePrintSignRouteBiosEvents
import SlispCompiler.Correctness.FullImageExecutionControlFrame
import SlispCompiler.Correctness.FullImagePrintSignBranchExecutionBiosEvents
import SlispCompiler.Correctness.FullImagePrintRouteJumpExecutionBiosEvents

/- Actual PRINT execution with no fixed DX role. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_sign_route_bios_events_execution_resources
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 10=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+14))
    (queue : before.bus.machine.prefetch.bytes=if (target+14)%2=0 then [] else [0x78])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if (target+14)%2=0 then 14 else 15)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if before.bus.machine.arch.flags.sign then 2 else 3) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if before.bus.machine.arch.flags.sign then 2 else 3) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if before.bus.machine.arch.flags.sign then 2 else 3) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if before.bus.machine.arch.flags.sign then 122 else 174) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let queued : Bool := decide (¬(target+14)%2=0)
  have branchQueue : before.bus.machine.prefetch.bytes=if queued then [0x78] else [] := by
    by_cases even : (target+14)%2=0 <;> simpa [queued,even] using queue
  have branchNext : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if queued then 1 else 0)) := by
    by_cases even : (target+14)%2=0 <;> simpa [queued,even] using next
  have branchOdd : queued=true → (target+14)%2=1 := by
    simp only [queued,decide_eq_true_eq];omega
  obtain ⟨middle,event,run1,cpu1,core1,bios1,ip1,regs1,segments1,memory1,flags1,pre1,data1,words1,ready1,queue1,next1⟩ :=
    fullCompile_print_sign_branch_bios_events_execution_resources queued world profiles haltProfile waitProfile compiled pre data found entry branchQueue branchNext branchOdd platform ready
  cases sf : before.bus.machine.arch.flags.sign
  · simp only [sf,Bool.false_eq_true,ite_false] at ip1 queue1 next1 ⊢
    have skipQueue : middle.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
      by_cases even : (target+14)%2=0 <;> simpa [queued,even] using queue1
    have skipNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+PrintRouteJumpSlot.skip.offset+(if queued then 1 else 0)) := by
      by_cases even : (target+14)%2=0 <;> simpa [queued,even,PrintRouteJumpSlot.offset] using next1
    have skipOdd : queued=true → (target+PrintRouteJumpSlot.skip.offset)%2=1 := by
      simp only [queued,decide_eq_true_eq,PrintRouteJumpSlot.offset];omega
    obtain ⟨afterSkip,events2,run2,cpu2,core2,bios2,ip2,regs2,segments2,memory2,flags2,pre2,data2,words2,quiet2⟩ :=
      fullCompile_print_route_jump_bios_events_execution_resources .skip queued world profiles haltProfile waitProfile compiled pre1 data1 found ip1 skipQueue skipNext skipOdd platform {ready1 with inputs:=rfl}
    obtain ⟨final,events3,run3,cpu3,core3,bios3,ip3,regs3,segments3,memory3,flags3,pre3,data3,words3,quiet3⟩ :=
      fullCompile_print_route_jump_bios_events_execution_resources .atom false world profiles haltProfile waitProfile compiled pre2 data2 found ip2 quiet2.queue
        (by simpa [PrintRouteJumpSlot.offset,PrintRouteJumpSlot.destination] using quiet2.cursor.trans ip2)
        (by intro h;cases h) platform {quiet2.toNativeReady with inputs:=rfl}
    have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
      fullImageConsCpu_steps_trans (.succ cpu1 (.zero _)) (fullImageConsCpu_steps_trans cpu2 cpu3)
    exact ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) (RunControl.steps_trans run2 run3),cpu,
      SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,ip3,
      regs3.trans (regs2.trans regs1),segments3.trans (segments2.trans segments1),memory3.trans (memory2.trans memory1),
      flags3.trans (flags2.trans flags1),pre3,data3,fun offset => (words3 offset).trans ((words2 offset).trans (words1 offset)),
      {quiet3 with inputs:=quiet3.inputs.trans (quiet2.inputs.trans ready1.inputs)}⟩
  · simp only [sf,ite_true] at ip1 queue1 next1 ⊢
    obtain ⟨final,events2,run2,cpu2,core2,bios2,ip2,regs2,segments2,memory2,flags2,pre2,data2,words2,quiet2⟩ :=
      fullCompile_print_route_jump_bios_events_execution_resources .cell false world profiles haltProfile waitProfile compiled pre1 data1 found ip1 queue1
        (by simpa [PrintRouteJumpSlot.offset] using next1) (by intro h;cases h) platform {ready1 with inputs:=rfl}
    have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch :=
      fullImageConsCpu_steps_trans (.succ cpu1 (.zero _)) cpu2
    exact ⟨final,_,RunControl.steps_trans (.next run1 (.refl _)) run2,cpu,
      SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,ip2,
      regs2.trans regs1,segments2.trans segments1,memory2.trans memory1,flags2.trans flags1,pre2,data2,
      fun offset => (words2 offset).trans (words1 offset),{quiet2 with inputs:=quiet2.inputs.trans ready1.inputs}⟩


end SlispCompiler.Correctness
