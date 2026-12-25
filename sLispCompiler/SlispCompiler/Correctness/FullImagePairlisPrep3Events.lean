import SlispCompiler.Correctness.FullImagePairlisMovResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisPrep3Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisMovReturned true profiles
    (fullImagePairlisMovReturned false profiles (fullImagePairlisPushReturned profiles before))

/-- Actual349 PUSH and351/353 MOVs construct the same full-image355 caller
state. Only the PUSH spends stack reserve; queuedE8 is derived from RAM. -/
theorem fullCompile_pairlis_prep3_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve ≤ reserve)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisPrep3Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch
        (fullImagePairlisPrep3Returned profiles before).bus.machine.arch ∧
      (fullImagePairlisPrep3Returned profiles before).bus.machine.arch =
        fullImagePairlisMovArch true (fullImagePairlisMovArch false (gcFresh308After before.bus.machine.arch)) ∧
      FullImageCallPre image semantic (fullImagePairlisPrep3Returned profiles before).bus.machine.arch
        limit childReserve localEnvironment ∧
      FullImagePairlisQueuedQuiet before (fullImagePairlisPrep3Returned profiles before) 0xe8 355 356 := by
  let first := fullImagePairlisPushReturned profiles before
  let second := fullImagePairlisMovReturned false profiles first
  let final := fullImagePairlisPrep3Returned profiles before
  obtain ⟨run1,core1,arch1⟩ := fullCompile_pairlis_push_events profiles haltProfile waitProfile compiled
    pre.runtimeWrites pre.codeSegment platform quiet
  have common1 : FullImageCallPre image semantic first.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch1];exact fullImage_pairlis_push_resources compiled pre covered
  have quiet1 := fullImage_pairlis_push_quiet profiles before quiet
  obtain ⟨run2,core2,arch2⟩ := fullCompile_pairlis_mov_events (before := first) false profiles haltProfile waitProfile
    compiled common1.runtimeWrites common1.codeSegment platform {quiet1 with inputs := rfl}
  have actual2 : second.bus.machine.arch = fullImagePairlisMovArch false first.bus.machine.arch :=
    fullImage_pairlis_mov_returned_arch false profiles first
  have common2 : FullImageCallPre image semantic second.bus.machine.arch limit childReserve localEnvironment := by
    rw [actual2];exact fullImage_pairlis_mov_resources false common1
  have quiet2 := fullImage_pairlis_mov_quiet false profiles first {quiet1 with inputs := rfl}
  obtain ⟨run3,core3,arch3⟩ := fullCompile_pairlis_mov_events (before := second) true profiles haltProfile waitProfile
    compiled common2.runtimeWrites common2.codeSegment platform {quiet2 with inputs := rfl}
  have actual3 : final.bus.machine.arch = fullImagePairlisMovArch true second.bus.machine.arch :=
    fullImage_pairlis_mov_returned_arch true profiles second
  have common3 : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [actual3];exact fullImage_pairlis_mov_resources true common2
  have quiet3 := fullImage_pairlis_mov_quiet true profiles second {quiet2 with inputs := rfl}
  have same : final.bus.machine.arch =
      fullImagePairlisMovArch true (fullImagePairlisMovArch false (gcFresh308After before.bus.machine.arch)) := by
    rw [actual3,actual2,arch1]
  exact ⟨_,.next run1 (.next run2 (.next run3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),same,common3,
    {quiet3 with inputs := quiet3.inputs.trans (quiet2.inputs.trans quiet1.inputs)}⟩

end SlispCompiler.Correctness
