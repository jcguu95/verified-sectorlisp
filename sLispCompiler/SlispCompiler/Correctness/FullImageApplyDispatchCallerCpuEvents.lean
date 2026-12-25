import SlispCompiler.Correctness.FullImageApplyDispatchCpuEvents

/- Real Apply334 dispatch preserves every caller word and register without
fixing a return address or supplying a successful prefix history.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
theorem fullCompile_apply_dispatch2_caller_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {function localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=334)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageApplyDispatch2Returned auxiliary profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch
        (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch.ip=
        (if (SectorLisp.X86.encodePtr function).toNat<32768 then 251 else 338) ∧
      SectorLisp.X86.PairlisControlFrame before.bus.machine.arch (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before (fullImageApplyDispatch2Returned auxiliary profiles before) := by
  let one := fullImageApplyDispatchReturned .test auxiliary profiles before
  let final := fullImageApplyDispatch2Returned auxiliary profiles before
  obtain ⟨step1,core1,arch1,quiet1⟩ := fullCompile_apply_dispatch_site_cpu_events .test auxiliary profiles haltProfile waitProfile
    compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  have firstFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch one.bus.machine.arch := by
    rw [fullImage_apply_dispatch_returned_arch];exact fullImage_apply_dispatch_frame .test auxiliary _
  have firstCommon := fullImageCallPre_readonly_control pre firstFrame
  have ip1 : one.bus.machine.arch.ip = 336 := by
    rw [show one.bus.machine.arch = SectorLisp.X86.applyTest auxiliary before.bus.machine.arch from arch1]
    exact SectorLisp.X86.apply_test_ip auxiliary entry
  obtain ⟨step2,core2,arch2,quiet2⟩ := fullCompile_apply_dispatch_site_cpu_events (before := one) .branch false profiles haltProfile waitProfile
    compiled firstCommon.runtimeWrites firstCommon.codeSegment ip1 platform {quiet1 with inputs := rfl}
  have core : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ core1 (.succ core2 (.zero _))
  have same : final.bus.machine.arch = SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch := by
    exact arch2.trans (congrArg (fun st => SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.applyDispatchSiteInstruction .branch) 2 st) arch1)
  have frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [same];exact SectorLisp.X86.apply_dispatch_frame auxiliary _
  have common := fullImageCallPre_readonly_control pre frame
  have ip : final.bus.machine.arch.ip = if (SectorLisp.X86.encodePtr function).toNat < 32768 then 251 else 338 := by
    rw [same,SectorLisp.X86.apply_dispatch_ip auxiliary entry]
    have flags := (SectorLisp.X86.apply_test_flags auxiliary before.bus.machine.arch).2
    rw [functionWord] at flags
    by_cases small : (SectorLisp.X86.encodePtr function).toNat < 32768
    · rw [flags.mpr small,if_pos small];rfl
    · have sign : (SectorLisp.X86.applyTest auxiliary before.bus.machine.arch).flags.sign = true := by
        cases h : (SectorLisp.X86.applyTest auxiliary before.bus.machine.arch).flags.sign
        · exact False.elim (small (flags.mp h))
        · rfl
      rw [sign,if_neg small];rfl
  exact ⟨_,.next step1 (.next step2 (.refl _)),core,same,common,ip,frame,{quiet2 with inputs:=rfl}⟩

end SlispCompiler.Correctness
