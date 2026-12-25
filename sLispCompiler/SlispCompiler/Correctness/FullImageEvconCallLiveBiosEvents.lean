import SlispCompiler.Correctness.FullImageStackBoundaryLive
import SlispCompiler.Correctness.FullImageEvconCallBiosEvents
import SlispCompiler.Correctness.FullImageEvconCallLiveResources
import SlispCompiler.Correctness.FullImageEvconPushLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconMovLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconLodsLiveBiosEvents

/- Actual predicate CALL ingress with current heap and live resources.
Original proofs and loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_call_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve)
    (entry : before.bus.machine.arch.ip=394) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=397 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (FullImageStackBoundary before.bus.machine.arch → FullImageStackBoundary final.bus.machine.arch) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageEvconCallReturned profiles before
  obtain ⟨event,run,core,common,boundaryFrame,ip,returnWord,resumed⟩ :=
    fullCompile_evcon_call_live_events profiles haltProfile waitProfile compiled pre covered entry floor platform quiet
  have cpu := fullCompile_evcon_call_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  refine ⟨final,event,run,core,bios,ip,returnWord,rfl,?_,common,boundaryFrame,?_,resumed⟩
  · intro reg distinct
    change (fullImageEvconCallArch before.bus.machine.arch).regs reg=_
    simp [fullImageEvconCallArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]
  · intro offset above bounded
    exact fullImage_evcon_call_caller_word ss lower pre.room.upper above bounded

end SlispCompiler.Correctness
