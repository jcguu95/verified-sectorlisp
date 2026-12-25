import SlispCompiler.Correctness.FullImagePrintSignBranchBiosEvents
import SlispCompiler.Correctness.FullImageExecutionControlFrame
import SlispCompiler.Correctness.FullImageShortBranchExecutionResources

/- Actual PRINT execution with no fixed DX role. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_sign_branch_bios_events_execution_resources (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 10=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+14))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x78] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if queued then 1 else 0)))
    (oddQueued : queued=true → (target+14)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else 16)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.sign then [] else if (target+14)%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else if (target+14)%2=0 then 16 else 17)) := by
  obtain ⟨bound,bytes⟩ := fullCompile_print_sign_branch_loaded compiled pre.nativeCode pre.codeSegment found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,readyFinal⟩ :=
    fullImage_short_branch_execution_execution_resources 3 .sign queued profiles haltProfile waitProfile pre data bytes fixed (by omega) entry
      queue next oddQueued platform ready
  have cpu := fullImage_native_cpu_step_restrict
    (fullImage_short_branch_returned_cpu 3 .sign queued profiles (target+14) before bytes entry) core
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else 16)) := by
    rw [arch]
    exact fullImage_print_sign_branch_ip entry
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [arch,← fullImage_short_branch_arch 3 .sign before.bus.machine.arch]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have consumed := fullCompile_print_sign_consumed_queue queued compiled pre.nativeCode pre.codeSegment found oddQueued
  have emittedArch := arch.trans (fullImage_short_branch_arch 3 .sign before.bus.machine.arch).symm
  have queues : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.sign then [] else if (target+14)%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else if (target+14)%2=0 then 16 else 17)) := by
    rw [prefetch]
    cases sf : before.bus.machine.arch.flags.sign
    · simpa only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sf,Bool.false_eq_true,ite_false] using consumed
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sf,ite_true]
      rw [emittedArch] at ip
      simp only [sf,ite_true] at ip
      exact ⟨True.intro,ip⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),ip,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,
    common,loaded,words,readyFinal,queues.1,queues.2⟩


end SlispCompiler.Correctness
