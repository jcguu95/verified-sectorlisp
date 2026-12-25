import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageNativeCallerReturnBoundarySourceEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Fresh/queued native RET and actual queued RET387 construct terminal
   return frames without the old SP+3 upper premise. Aided by Muse Spark and Codex. -/
theorem fullImage_native_ret_terminal_execution (world : SectorLisp.X86.BiosWorld)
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
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,event,run,core,cpu,bios,arch,ip,sp,regs,words,resumed⟩ :=
    fullImage_native_caller_ret_source_events world queued profiles haltProfile waitProfile
      opcode queue next platform quiet
  have common : FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment := by
    apply pre.return_terminal_control
    all_goals rw [arch];rfl
  exact ⟨final,event,run,core,cpu,bios,arch,ip,sp,regs,common,words,resumed⟩

theorem fullCompile_assoc_ret_terminal_execution {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xc3 387 388) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageAssocRetReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_assoc_ret_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have arch : final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch := rfl
  have common := pre.return_terminal_control (final := final.bus.machine.arch) rfl rfl rfl rfl
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,arch,rfl,rfl,?_,common,words,finalQuiet⟩
  intro reg distinct
  rw [arch]
  simp only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_ret_terminal_execution
#print axioms SlispCompiler.Correctness.fullCompile_assoc_ret_terminal_execution
