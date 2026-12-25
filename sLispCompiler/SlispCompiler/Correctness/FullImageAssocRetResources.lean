import SlispCompiler.Correctness.FullImageAssocRetEvents
import SlispCompiler.Correctness.FullImageReturnResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImageAssocRetReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageAssocRetReturned profiles before).bus.machine.arch.flags
      (fullImageAssocRetReturned profiles before).bus.machine.pending
      (fullImageAssocRetReturned profiles before).bus.machine.recognition
      (fullImageAssocRetReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocRetReturned,InputControl.afterInstruction,fullImageAssocRetRetired,
      ExecutionPhases.retire,fullImageAssocRetData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageAssocRetConsumed,Prefetch.consume,fullImageGcRetDecoded,fullImageGcRetArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageAssocRetReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageAssocRetReturned profiles before).bus
      (fullImageAssocRetReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageAssocRetReturned,InputControl.afterInstruction,
    fullImageAssocRetRetired,ExecutionPhases.retire,fullImageGcRetDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageAssocRetData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageAssocRetConsumed,Prefetch.consume,unlocked] using noGrant

/-- Actual runtime RET387 consumes the natural queued C3, reads the real return slot and
retires in the SAME event/Core step, preserving full source/caller resources. -/
theorem fullCompile_assoc_ret_execution {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xc3 387 388) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageAssocRetReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_assoc_ret_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have arch : final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch := rfl
  have common := pre.return_control (final := final.bus.machine.arch) rfl rfl rfl upper rfl
  have loaded : DataBytesLoaded image final.bus.machine.arch := data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,arch,rfl,rfl,?_,common,loaded,words,finalQuiet⟩
  intro reg distinct
  rw [arch]
  simpa only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]

end SlispCompiler.Correctness
