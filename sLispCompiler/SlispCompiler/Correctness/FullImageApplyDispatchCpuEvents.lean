import SlispCompiler.Correctness.FullImageApplyDispatchPost
import SlispCompiler.Correctness.FullImageApplyCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_apply_dispatch_site_cpu_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (site : SectorLisp.X86.ApplyDispatchSite) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine
        (BitVec.ofNat 16 (SectorLisp.X86.applyDispatchSiteOffset site))) [] [] before.inputs))
      (.ordinary (fullImageApplyDispatchReturned site auxiliary profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch ∧
    (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch = SectorLisp.X86.RuntimeCore.execute auxiliary
      (SectorLisp.X86.applyDispatchSiteInstruction site) 2 before.bus.machine.arch ∧
    FullImageGcRecursiveEventQuiet before (fullImageApplyDispatchReturned site auxiliary profiles before) := by
  obtain ⟨run,core,same,quietPost⟩ := fullCompile_apply_dispatch_site_events site auxiliary profiles haltProfile waitProfile compiled runtime cs entry platform quiet
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageApplyDispatchReturned site auxiliary profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_apply_dispatch_site_cpu site auxiliary compiled runtime cs entry
  exact ⟨run,cpu,same,quietPost⟩
theorem fullCompile_apply_dispatch2_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {origin : ArchitecturalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {function values localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageApplyEntryPost image semantic origin before.bus.machine.arch limit reserve function values localEnvironment mark)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageApplyDispatch2Returned auxiliary profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch
        (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch ∧
      FullImageApplyDispatchPost image semantic origin (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch
        limit reserve function values localEnvironment mark ∧
      FullImageGcRecursiveEventQuiet before (fullImageApplyDispatch2Returned auxiliary profiles before) := by
  let one := fullImageApplyDispatchReturned .test auxiliary profiles before
  let final := fullImageApplyDispatch2Returned auxiliary profiles before
  obtain ⟨step1,core1,arch1,quiet1⟩ := fullCompile_apply_dispatch_site_cpu_events .test auxiliary profiles haltProfile waitProfile
    compiled pre.common.runtimeWrites pre.common.codeSegment pre.entry platform quiet
  have firstFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch one.bus.machine.arch := by
    rw [fullImage_apply_dispatch_returned_arch];exact fullImage_apply_dispatch_frame .test auxiliary _
  have firstCommon := fullImageCallPre_readonly_control pre.common firstFrame
  have ip1 : one.bus.machine.arch.ip = 336 := by
    rw [show one.bus.machine.arch = SectorLisp.X86.applyTest auxiliary before.bus.machine.arch from arch1]
    exact SectorLisp.X86.apply_test_ip auxiliary pre.entry
  obtain ⟨step2,core2,arch2,quiet2⟩ := fullCompile_apply_dispatch_site_cpu_events (before := one) .branch false profiles haltProfile waitProfile
    compiled firstCommon.runtimeWrites firstCommon.codeSegment ip1 platform {quiet1 with inputs := rfl}
  have core : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ core1 (.succ core2 (.zero _))
  have same : final.bus.machine.arch = SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch := by
    exact arch2.trans (congrArg (fun st => SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.applyDispatchSiteInstruction .branch) 2 st) arch1)
  have frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [same];exact SectorLisp.X86.apply_dispatch_frame auxiliary _
  have common := fullImageCallPre_readonly_control pre.common frame
  have ip : final.bus.machine.arch.ip = if (SectorLisp.X86.encodePtr function).toNat < 32768 then 251 else 338 := by
    rw [same,SectorLisp.X86.apply_dispatch_ip auxiliary pre.entry]
    have flags := (SectorLisp.X86.apply_test_flags auxiliary before.bus.machine.arch).2
    rw [pre.functionWord] at flags
    by_cases small : (SectorLisp.X86.encodePtr function).toNat < 32768
    · rw [flags.mpr small,if_pos small];rfl
    · have sign : (SectorLisp.X86.applyTest auxiliary before.bus.machine.arch).flags.sign = true := by
        cases h : (SectorLisp.X86.applyTest auxiliary before.bus.machine.arch).flags.sign
        · exact False.elim (small (flags.mp h))
        · rfl
      rw [sign,if_neg small];rfl
  have trace : SectorLisp.X86.ArchitectureCore.Steps 5 origin final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans pre.trace (SectorLisp.X86.ArchitectureCore.base_steps_lift core)
  have savedMark : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark := by
    simpa only [SectorLisp.X86.loadWord,frame.registers,frame.memory,frame.segments] using pre.savedMark
  have savedEnvironment : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment := by
    simpa only [SectorLisp.X86.loadWord,frame.registers,frame.memory,frame.segments] using pre.savedEnvironment
  have returnWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 440 := by
    simpa only [SectorLisp.X86.loadWord,frame.registers,frame.memory,frame.segments] using pre.returnWord
  have callers : ∀ offset : Word, (origin.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord origin .ss offset := by
    intro offset above below
    simpa only [SectorLisp.X86.loadWord,frame.memory,frame.segments] using pre.callerWords offset above below
  have post : FullImageApplyDispatchPost image semantic origin final.bus.machine.arch limit reserve function values localEnvironment mark :=
    ⟨trace,common,ip,(congrFun frame.registers .ax).trans pre.functionWord,pre.functionBound,
      (congrFun frame.registers .si).trans pre.valuesWord,pre.valuesBound,savedMark,savedEnvironment,
      returnWord,(congrFun frame.registers .sp).trans pre.stack,callers⟩
  exact ⟨_,.next step1 (.next step2 (.refl _)),core,same,post,{quiet2 with inputs := rfl}⟩

end SlispCompiler.Correctness
