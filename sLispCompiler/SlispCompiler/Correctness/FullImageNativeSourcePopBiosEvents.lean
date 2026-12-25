import SlispCompiler.Correctness.FullImageNativeSourceMovePopBios
import SlispCompiler.Correctness.FullImageFreshPopSiEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual compiler POP SI at+36 constructs a RAM stack-read bus epoch and
SAME CPU/Core/BIOS state at+37, restores the real word and releases reserve2.
The actual consumed prefetch queue is preserved, including aligned refill. -/
theorem fullCompile_native_source_pop_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+36))
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
      final.bus.machine.prefetch.nextOffset=(fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset := by
  obtain ⟨head,tail,cell,bound,loaded,moved,popped⟩ := fullCompile_native_source_tail_literals_loaded compiled nodeBound pre.nativeCode found
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5e := by
    have byte := popped 0 (BitVec.ofNat 8 0x5e) (by decide)
    simpa [fullImageRetCodeAddress,next,pre.codeSegment,entry] using byte
  let final := fullImageFreshPopSiReturned profiles before
  have run := fullImage_fresh_pop_si_event_step profiles haltProfile waitProfile queue opcode ready.owner platform ready.world ready.running
    ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    nativeSourceSi_pop_cpu popped pre.codeSegment entry
  have core := fullImage_fresh_pop_si_returned_core profiles before next opcode
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] := .cpu cpu (.zero _ world)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment := pre.pop_si_restore upper
  have frame := fullImage_fresh_pop_si_returned_frame profiles before
  have control := fullImage_fresh_pop_si_returned_control profiles before
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (site+37) := by
    rw [frame.2.2.2.2.2.2.2,entry];exact BitVec.ofNat_add_ofNat (site+36) 1
  have quiet : FullImageNativeEventReady before final :=
    ⟨frame.2.2.2.2.2.1.symm,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
      control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
      control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
      (congrArg (fun f => f.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
      fullImage_fresh_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,ip,rfl,frame.2.2.1,common,data,fun _ => rfl,quiet,frame.1,frame.2.1⟩
end SlispCompiler.Correctness
