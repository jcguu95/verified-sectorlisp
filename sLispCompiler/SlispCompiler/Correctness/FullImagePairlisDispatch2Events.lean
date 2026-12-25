import SlispCompiler.Correctness.FullImagePairlisDispatchEvents
import SlispCompiler.Correctness.FullImageApplyDispatchPost

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisDispatch2Returned (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :=
  fullImagePairlisDispatchReturned .branch false profiles
    (fullImagePairlisDispatchReturned .test auxiliary profiles before)

/-- Construct the actual TEST344/JE346 execution from compiler bytes and RAM.
The same endpoint retains all common resources and every caller stack word.
No successful execution or branch outcome is an input. -/
theorem fullCompile_pairlis_dispatch2_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 344)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisDispatch2Returned auxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.pairlisDispatch auxiliary before.bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch
        limit reserve localEnvironment ∧
      SectorLisp.X86.PairlisControlFrame before.bus.machine.arch
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch.ip =
        (if before.bus.machine.arch.regs .di = 0 then 404 else 348) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord
        (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch .ss offset =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisDispatch2Returned auxiliary profiles before) := by
  let one := fullImagePairlisDispatchReturned .test auxiliary profiles before
  let final := fullImagePairlisDispatch2Returned auxiliary profiles before
  obtain ⟨step1,core1,arch1,quiet1⟩ := fullCompile_pairlis_dispatch_site_events .test auxiliary profiles haltProfile waitProfile
    compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  have firstFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch one.bus.machine.arch := by
    rw [fullImage_pairlis_dispatch_returned_arch];exact fullImage_pairlis_dispatch_frame .test auxiliary _
  have firstCommon := fullImageCallPre_readonly_control pre firstFrame
  have ip1 : one.bus.machine.arch.ip = 346 := by
    rw [show one.bus.machine.arch = SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch from arch1]
    exact SectorLisp.X86.pairlis_test_ip auxiliary entry
  obtain ⟨step2,core2,arch2,quiet2⟩ := fullCompile_pairlis_dispatch_site_events (before := one) .branch false profiles haltProfile waitProfile
    compiled firstCommon.runtimeWrites firstCommon.codeSegment ip1 platform {quiet1 with inputs := rfl}
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch :=
    .succ core1 (.succ core2 (.zero _))
  have same : final.bus.machine.arch = SectorLisp.X86.pairlisDispatch auxiliary before.bus.machine.arch :=
    arch2.trans (congrArg (fun st => SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.pairlisDispatchSiteInstruction .branch) 2 st) arch1)
  have frame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [same];exact SectorLisp.X86.pairlis_dispatch_frame auxiliary _
  have common := fullImageCallPre_readonly_control pre frame
  have ip : final.bus.machine.arch.ip = if before.bus.machine.arch.regs .di = 0 then 404 else 348 := by
    rw [same,SectorLisp.X86.pairlis_dispatch_ip auxiliary entry]
    by_cases empty : before.bus.machine.arch.regs .di = 0
    · rw [(SectorLisp.X86.pairlis_test_zero auxiliary _).mpr empty,if_pos empty];rfl
    · have zero : (SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch).flags.zero = false := by
        cases h : (SectorLisp.X86.pairlisTest auxiliary before.bus.machine.arch).flags.zero
        · rfl
        · exact False.elim (empty ((SectorLisp.X86.pairlis_test_zero auxiliary _).mp h))
      rw [zero,if_neg empty];rfl
  have callers : ∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset
    simp only [SectorLisp.X86.loadWord,frame.memory,frame.segments]
  exact ⟨_,.next step1 (.next step2 (.refl _)),core,same,common,frame,ip,callers,{quiet2 with inputs := rfl}⟩

/-- Semantic NIL parameters select actual EvCadr404, with the original
Pairlis environment result; no fabricated RET is appended. -/
theorem fullImage_pairlis_dispatch2_nil {semantic : AssemblyLisp.EvalState}
    {before : InputControl.State Memory} {arguments localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (entry : before.bus.machine.arch.ip = 344)
    (parameters : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr (.atom 0))
    (environmentWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodePtr localEnvironment) :
    (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch.ip = 404 ∧
    (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch.regs .dx = SectorLisp.X86.encodePtr localEnvironment ∧
    AssemblyLisp.Pairlis semantic.data (.atom 0) arguments localEnvironment semantic.data localEnvironment := by
  have same : (fullImagePairlisDispatch2Returned auxiliary profiles before).bus.machine.arch =
      SectorLisp.X86.pairlisDispatch auxiliary before.bus.machine.arch := by
    unfold fullImagePairlisDispatch2Returned
    rw [fullImage_pairlis_dispatch_returned_arch,fullImage_pairlis_dispatch_arch,
      fullImage_pairlis_dispatch_returned_arch,fullImage_pairlis_dispatch_arch]
    rfl
  have empty : before.bus.machine.arch.regs .di = 0 := by simpa [SectorLisp.X86.encodePtr] using parameters
  have frame := SectorLisp.X86.pairlis_dispatch_frame auxiliary before.bus.machine.arch
  rw [same]
  refine ⟨?_,(congrFun frame.registers .dx).trans environmentWord,.nil _ _ _⟩
  rw [SectorLisp.X86.pairlis_dispatch_ip auxiliary entry,(SectorLisp.X86.pairlis_test_zero auxiliary _).mpr empty]
  rfl

end SlispCompiler.Correctness
