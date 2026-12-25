import SlispCompiler.Correctness.FullImageGcPaddingAddEvents
import SlispCompiler.Correctness.FullImageGcFuelRuntimeRep

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcPadding7Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageGcPaddingAddReturned profiles (fullImageGcNop6Returned profiles before)

/-- The actual compiler-patched full image reaches448 by six NOPs and
ADD DL,DL. The constructed event and Core endpoints equal the pure padding
state; no unpatched RuntimeCodeLoaded or successful trace is an input. -/
theorem fullCompile_gc_padding7_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 440) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageGcPadding7Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch ∧
      (fullImageGcPadding7Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding7 before.bus.machine.arch ∧
      (fullImageGcPadding7Returned profiles before).bus.machine.arch.ip = 448 ∧
      FullImageGcRecursiveEventQuiet before (fullImageGcPadding7Returned profiles before) := by
  obtain ⟨events,run,core,same,ip,postQuiet⟩ := fullCompile_gc_nop6_events profiles haltProfile waitProfile compiled runtime cs entry platform quiet
  let middle := fullImageGcNop6Returned profiles before
  have frame : SectorLisp.X86.EvalGcPaddingFrame before.bus.machine.arch middle.bus.machine.arch := by
    rw [show middle.bus.machine.arch = SectorLisp.X86.evalGcPadding6 before.bus.machine.arch from same]
    exact ⟨rfl,rfl,by intro r apart;cases r <;> rfl,rfl,rfl,rfl⟩
  have runtimeMiddle : RuntimePatchesLoaded image middle.bus.machine.arch := by
    intro offset byte member
    rw [frame.memory];exact runtime offset byte member
  have csMiddle : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun frame.segments .cs).trans cs
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle := {postQuiet with inputs := rfl}
  obtain ⟨step,coreStep,arch,finalIp,finalQuiet⟩ := fullCompile_gc_padding_add_events (before := middle)
    profiles haltProfile waitProfile compiled runtimeMiddle csMiddle ip platform middleQuiet
  have finalArch : (fullImageGcPadding7Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding7 before.bus.machine.arch := by
    rw [show (fullImageGcPadding7Returned profiles before).bus.machine.arch =
      SectorLisp.X86.RuntimeCore.execute false (SectorLisp.X86.evalGcPaddingInstruction .adjustDl) 2 middle.bus.machine.arch from arch,same]
    rfl
  exact ⟨_,RunControl.steps_trans run (.next step (.refl _)),
    fullImageGcArchitectureCore_steps_trans core (.succ coreStep (.zero _)),finalArch,finalIp,
    {finalQuiet with inputs := rfl}⟩

/-- Runtime representation, shared reserve and executable byte provenance
transfer to the SAME padding endpoint. DX is the actual doubled low byte;
no environment-word equality is invented. -/
theorem fullImage_gc_padding7_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} (profiles : ExecutionData.Profiles)
    (representation : SectorLisp.X86.RuntimeSpareRep semantic before.bus.machine.arch limit)
    (room : SectorLisp.X86.RuntimeStackRoom semantic before.bus.machine.arch limit reserve)
    (native : CodeBytesLoaded image before.bus.machine.arch)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (patched : PatchedRuntimeCodeLoaded image before.bus.machine.arch)
    (same : (fullImageGcPadding7Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding7 before.bus.machine.arch) :
    SectorLisp.X86.RuntimeSpareRep semantic (fullImageGcPadding7Returned profiles before).bus.machine.arch limit ∧
    SectorLisp.X86.RuntimeStackRoom semantic (fullImageGcPadding7Returned profiles before).bus.machine.arch limit reserve ∧
    CodeBytesLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch ∧
    RuntimePatchesLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch ∧
    PatchedRuntimeCodeLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch ∧
    SectorLisp.X86.EvalGcPaddingFrame before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
  have frame : SectorLisp.X86.EvalGcPaddingFrame before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
    rw [same];exact SectorLisp.X86.eval_gc_padding_frame _
  have sp := frame.registers .sp (by decide)
  have outRoom : SectorLisp.X86.RuntimeStackRoom semantic (fullImageGcPadding7Returned profiles before).bus.machine.arch limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact room.lower
    · rw [sp];exact room.upper
    · rw [sp];exact room.spare
    · intro symbol car cdr found;rw [sp];exact room.atomic symbol car cdr found
  have outNative : CodeBytesLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
    intro i byte found;rw [frame.memory];exact native i byte found
  have outRuntime : RuntimePatchesLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
    intro offset byte found;rw [frame.memory];exact runtime offset byte found
  have outPatched : PatchedRuntimeCodeLoaded image (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
    rcases patched with ⟨bytes,source,loaded⟩
    exact ⟨bytes,source,by intro offset inside;rw [frame.memory];exact loaded offset inside⟩
  refine ⟨?_,outRoom,outNative,outRuntime,outPatched,frame⟩
  rw [same];exact SectorLisp.X86.runtime_gc_padding_spare_rep representation

end SlispCompiler.Correctness
