import SlispCompiler.Correctness.FullImageApplyDispatchEvents
import SlispCompiler.Correctness.FullImageEvalApplyPrefixEntry
import SectorLisp.X86.BuiltinControlFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A proved control frame transports full runtime/native/patched/spare resources. -/
theorem fullImageCallPre_readonly_control {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before out : ArchitecturalState} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (frame : SectorLisp.X86.PairlisControlFrame before out) :
    FullImageCallPre image semantic out limit reserve environment := by
  have evaluation := SectorLisp.X86.builtin_control_eval_memory pre.representation.runtime.evaluation frame
  have representation := SectorLisp.X86.runtime_spare_readonly_rep pre.representation evaluation frame.memory frame.segments
  have room : SectorLisp.X86.RuntimeStackRoom semantic out limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [frame.registers];exact pre.room.lower
    · rw [frame.registers];exact pre.room.upper
    · rw [frame.registers];exact pre.room.spare
    · intro symbol car cdr found;rw [frame.registers];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image out := by intro i byte selected;rw [frame.memory];exact pre.nativeCode i byte selected
  have runtime : RuntimePatchesLoaded image out := by intro i byte selected;rw [frame.memory];exact pre.runtimeWrites i byte selected
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [frame.memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)

/-- Same actual function/values/caller resources after the real Apply dispatch. -/
structure FullImageApplyDispatchPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : ArchitecturalState) (limit reserve : Nat) (function values environment : Ptr) (mark : Nat) : Prop where
  trace : SectorLisp.X86.ArchitectureCore.Steps 5 before out
  common : FullImageCallPre image semantic out limit reserve environment
  entry : out.ip = if (SectorLisp.X86.encodePtr function).toNat < 32768 then 251 else 338
  functionWord : out.regs .ax = SectorLisp.X86.encodePtr function
  functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next function
  valuesWord : out.regs .si = SectorLisp.X86.encodePtr values
  valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values
  savedMark : SectorLisp.X86.loadWord out .ss (out.regs .sp+2) = SectorLisp.X86.encodeCell mark
  savedEnvironment : SectorLisp.X86.loadWord out .ss (out.regs .sp+4) = SectorLisp.X86.encodePtr environment
  returnWord : SectorLisp.X86.loadWord out .ss (out.regs .sp) = 440
  stack : out.regs .sp = before.regs .sp
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord out .ss offset = SectorLisp.X86.loadWord before .ss offset

def fullImageApplyDispatch2Returned (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :=
  fullImageApplyDispatchReturned .branch false profiles (fullImageApplyDispatchReturned .test auxiliary profiles before)

/-- Both real event steps start at the established prefix endpoint. AF is
arbitrary, while actual SF determines251/338. All runtime/caller resources
belong to this SAME endpoint; no Apply body or return history is assumed. -/
theorem fullCompile_apply_dispatch2_events {text : String} {image : Image}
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
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch
        (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch ∧
      FullImageApplyDispatchPost image semantic origin (fullImageApplyDispatch2Returned auxiliary profiles before).bus.machine.arch
        limit reserve function values localEnvironment mark ∧
      FullImageGcRecursiveEventQuiet before (fullImageApplyDispatch2Returned auxiliary profiles before) := by
  let one := fullImageApplyDispatchReturned .test auxiliary profiles before
  let final := fullImageApplyDispatch2Returned auxiliary profiles before
  obtain ⟨step1,core1,arch1,quiet1⟩ := fullCompile_apply_dispatch_site_events .test auxiliary profiles haltProfile waitProfile
    compiled pre.common.runtimeWrites pre.common.codeSegment pre.entry platform quiet
  have firstFrame : SectorLisp.X86.PairlisControlFrame before.bus.machine.arch one.bus.machine.arch := by
    rw [fullImage_apply_dispatch_returned_arch];exact fullImage_apply_dispatch_frame .test auxiliary _
  have firstCommon := fullImageCallPre_readonly_control pre.common firstFrame
  have ip1 : one.bus.machine.arch.ip = 336 := by
    rw [show one.bus.machine.arch = SectorLisp.X86.applyTest auxiliary before.bus.machine.arch from arch1]
    exact SectorLisp.X86.apply_test_ip auxiliary pre.entry
  obtain ⟨step2,core2,arch2,quiet2⟩ := fullCompile_apply_dispatch_site_events (before := one) .branch false profiles haltProfile waitProfile
    compiled firstCommon.runtimeWrites firstCommon.codeSegment ip1 platform {quiet1 with inputs := rfl}
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ core1 (.succ core2 (.zero _))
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
    fullImageGcArchitectureCore_steps_trans pre.trace core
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
