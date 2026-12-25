import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageQueuedPopSiEvents
import SlispCompiler.Correctness.FullImagePopSiExecutionRestoreResources
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual queued POP133 reads the saved tail and restores two reserve bytes.
It consumes retained5E without fetching TEST134. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_tail_pop_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=133)
    (queue : before.bus.machine.prefetch.bytes=[0x5e]) (cursor : before.bus.machine.prefetch.nextOffset=134)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=134 ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=134 := by
  let final := fullImageQueuedPopSiReturned profiles before
  have run := fullImage_queued_pop_si_event_step profiles haltProfile waitProfile queue quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have own := fullCompile_print_list_site_step .restoreTail false compiled pre.runtimeWrites pre.codeSegment entry
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := ⟨false,own⟩
  have ready : FullImageNativeEventReady before final :=
    ⟨rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_queued_pop_si_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_queued_pop_si_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have regs (reg : SectorLisp.X86.Reg) (si : reg≠.si) (sp : reg≠.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    change (SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch).regs reg=_
    simp [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,si,sp]
  exact ⟨final,_,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),rfl,
    by change before.bus.machine.arch.ip+1=134;rw [entry];rfl,rfl,rfl,regs,rfl,rfl,rfl,
    pre.pop_si_restore upper,data,by intro offset;rfl,ready,rfl,cursor⟩
end SlispCompiler.Correctness
