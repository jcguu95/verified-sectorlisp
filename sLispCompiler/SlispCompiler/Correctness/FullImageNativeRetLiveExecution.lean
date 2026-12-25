import SlispCompiler.Correctness.FullImageAssocRetResources
import SlispCompiler.Correctness.FullImageRetFreshEventBridge
import SlispCompiler.Correctness.FullImageNativeSourceQuoteCpuBios

/- Current heap resources and actual caller return, independent of the initial
data image. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_ret_queued_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queue : before.bus.machine.prefetch.bytes=[0xc3])
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0xc3]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocRetReturned profiles before)) := by
  let parsed := fullImage_assoc_ret_parsed before.bus.machine queue
  have grant : BusControl.grantDecision (fullImageAssocRetData before).bus before.inputs.hold=none := by
    simpa [fullImageAssocRetData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageAssocRetConsumed,Prefetch.consume,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageGcStack_read_epoch (before:=fullImageAssocRetData before) (inputs:=before.inputs)
    rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch) (fullImageAssocRetRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocRetData before) (fullImageGcRetArch before.bus.machine.arch) rfl history
      (fullImageGc_ret_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocRetReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocRetRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  exact run

/-- The fresh RAM fetch and queued consumption retire to the same complete
state because a near RET flushes the prefetch queue. -/
theorem fullImage_native_ret_returned_same (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    fullImageRetFreshReturned profiles before=fullImageAssocRetReturned profiles before := rfl

/-- Actual RAM C3, real SS:SP and either genuine entry queue construct one
event/Core/CPU/BIOS return. No successful execution is an input. -/
theorem fullImage_native_ret_live_execution (world : SectorLisp.X86.BiosWorld)
    (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0xc3)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xc3] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageAssocRetReturned profiles before
  have run : ∃ event,RunControl.Step environment profiles haltProfile waitProfile
      (.ordinary before) event (.ordinary final) := by
    cases queued
    · simp only [Bool.false_eq_true,ite_false] at queue next
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by
        have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
        exact next.trans zero
      have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xc3 := by
        simpa only [fullImageRetCodeAddress,cursor] using opcode
      have step := fullImage_ret_fresh_event_step profiles haltProfile waitProfile queue actual quiet.owner
        platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle
        quiet.acknowledge quiet.decision quiet.noGrant
      rw [fullImage_native_ret_returned_same] at step
      exact ⟨_,step⟩
    · simp only [ite_true] at queue
      exact ⟨_,fullImage_native_ret_queued_event_step profiles haltProfile waitProfile queue platform quiet⟩
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=
      195::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=195::_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core .ret))),1) := by rw [fetched];rfl
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨.base (.base (.base (.core .ret))),1,decoded,.base false (.base (.base (.core .ret))) 1 before.bus.machine.arch⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    fullImageCons_base_cpu decoded
  have bios := SectorLisp.X86.bios_execution_base_steps (SectorLisp.X86.RuntimeCore.Steps.succ cpu (.zero _)) world
  have arch : final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch := rfl
  have common := pre.return_control (final:=final.bus.machine.arch) rfl rfl rfl upper rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  obtain ⟨event,step⟩ := run
  refine ⟨final,event,step,core,cpu,bios,arch,rfl,rfl,?_,common,(fun _ => rfl),finalQuiet⟩
  intro reg distinct
  rw [arch]
  simpa only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]

end SlispCompiler.Correctness
