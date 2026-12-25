import SlispCompiler.Correctness.FullImageGcNopPairEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcNop6Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageGcNopPairReturned profiles (fullImageGcNopPairReturned profiles (fullImageGcNopPairReturned profiles before))

/-- Three actual aligned fetch/retained-byte pairs reach446, with the SAME
six-step Core endpoint and the original evaluator memory/stack/register frame. -/
theorem fullCompile_gc_nop6_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 440) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageGcNop6Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch (fullImageGcNop6Returned profiles before).bus.machine.arch ∧
      (fullImageGcNop6Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding6 before.bus.machine.arch ∧
      (fullImageGcNop6Returned profiles before).bus.machine.arch.ip = 446 ∧
      FullImageGcRecursiveEventQuiet before (fullImageGcNop6Returned profiles before) := by
  let one := fullImageGcNopPairReturned profiles before
  let two := fullImageGcNopPairReturned profiles one
  obtain ⟨events1,quiet1⟩ := fullCompile_gc_nop_pair_events .first profiles haltProfile waitProfile compiled runtime cs entry
    (quiet.cursor.trans entry) platform quiet
  have frame1 := fullImage_gc_nop_pair_frame profiles before
  have ip1 : one.bus.machine.arch.ip = 442 := by rw [show one.bus.machine.arch.ip = before.bus.machine.arch.ip+2 from frame1.2.2.2.2,entry];rfl
  have q1 : FullImageGcRecursiveEventQuiet one one := {quiet1 with inputs := rfl}
  obtain ⟨events2,quiet2⟩ := fullCompile_gc_nop_pair_events (before := one) .second profiles haltProfile waitProfile compiled runtime cs ip1
    (quiet1.cursor.trans ip1) platform q1
  have frame2 := fullImage_gc_nop_pair_frame profiles one
  have ip2 : two.bus.machine.arch.ip = 444 := by rw [show two.bus.machine.arch.ip = one.bus.machine.arch.ip+2 from frame2.2.2.2.2,ip1];rfl
  have q2 : FullImageGcRecursiveEventQuiet two two := {quiet2 with inputs := rfl}
  obtain ⟨events3,quiet3⟩ := fullCompile_gc_nop_pair_events (before := two) .third profiles haltProfile waitProfile compiled runtime cs ip2
    (quiet2.cursor.trans ip2) platform q2
  have core1 := fullCompile_gc_nop_pair_core .first profiles before compiled runtime cs entry
  have core2 := fullCompile_gc_nop_pair_core .second profiles one compiled runtime cs ip1
  have core3 := fullCompile_gc_nop_pair_core .third profiles two compiled runtime cs ip2
  have core := fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans core1 core2) core3
  have exactArch : (fullImageGcNop6Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding6 before.bus.machine.arch := rfl
  have ip3 : (fullImageGcNop6Returned profiles before).bus.machine.arch.ip = 446 := by
    rw [show (fullImageGcNop6Returned profiles before).bus.machine.arch.ip = two.bus.machine.arch.ip+2 from
      (fullImage_gc_nop_pair_frame profiles two).2.2.2.2,ip2];rfl
  exact ⟨_,RunControl.steps_trans (RunControl.steps_trans events1 events2) events3,core,exactArch,ip3,
    {quiet3 with inputs := rfl}⟩

end SlispCompiler.Correctness
