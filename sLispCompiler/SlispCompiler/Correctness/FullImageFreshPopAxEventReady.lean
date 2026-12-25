import SlispCompiler.Correctness.FullImageFreshPopAxEvents
import SlispCompiler.Correctness.FullImageNativePopSiExecutionResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/- Actual fresh POP AX event execution consumes procedure-independent
full-image resources. 
Aided by Muse Spark and Codex. -/
theorem fullImage_native_pop_ax_event_ready
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x58)
    (queue : before.bus.machine.prefetch.bytes= [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopAxReturned profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch world world [] ∧
      (fullImageFreshPopAxReturned profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .ax) 1 before.bus.machine.arch ∧
      FullImageNativeEventReady before (fullImageFreshPopAxReturned profiles before) ∧
      (fullImageFreshPopAxReturned profiles before).bus.machine.prefetch.bytes=
        (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
      (fullImageFreshPopAxReturned profiles before).bus.machine.prefetch.nextOffset=
        (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x58] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+(0#16)))).toNat]=[88]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x58]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.pop .ax)))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageFreshPopAxReturned profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .ax) 1 before.bus.machine.arch := rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch := by rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch := by rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x58 := by rw [fullImageRetCodeAddress,next];exact opcode
  have run := fullImage_fresh_pop_ax_event_step profiles haltProfile waitProfile queue actual ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_pop_ax_returned_frame profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_ax_returned_control profiles before
  have quiet : FullImageNativeEventReady before (fullImageFreshPopAxReturned profiles before) :=
    ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
      fullImage_fresh_pop_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_fresh_pop_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,quiet,bytes,cursor⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_pop_ax_event_ready
