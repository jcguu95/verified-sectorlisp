import SlispCompiler.Correctness.FullImageNativeRetLiveExecution
import SlispCompiler.Correctness.FullImageExecutionReturnReserveResources

/- Real RET preserves machine resources after DX changes role in PutChar.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_runtime_ret_cache_view_events (world : SectorLisp.X86.BiosWorld)
    (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {cache : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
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
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) ∧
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
  have viewRegs : (SectorLisp.X86.setReg final.bus.machine.arch .bp cache).regs=
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) .sp (before.bus.machine.arch.regs .sp+2)).regs := by
    funext reg
    cases reg <;> rfl
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit (reserve+2) :=
    pre.return_control_restore rfl rfl viewRegs upper rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  obtain ⟨event,step⟩ := run
  refine ⟨final,event,step,core,cpu,bios,arch,rfl,rfl,?_,common,(fun _ => rfl),finalQuiet⟩
  intro reg distinct
  rw [arch]
  simp only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]


end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_runtime_ret_cache_view_events
