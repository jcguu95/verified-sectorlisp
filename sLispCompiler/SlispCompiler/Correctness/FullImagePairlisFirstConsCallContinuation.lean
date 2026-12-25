import SlispCompiler.Correctness.FullImagePairlisFirstConsCallResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_pairlis_first_cons_call_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch = fullImagePairlisFirstConsCallArch before.bus.machine.arch := rfl

theorem fullImage_pairlis_first_cons_call_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (quiet : FullImagePairlisQueuedQuiet before before 0xe8 355 356) :
    FullImageGcRecursiveEventQuiet before (fullImagePairlisFirstConsCallReturned profiles before) := by
  exact {
    world := rfl,inputs := rfl,queue := rfl,cursor := rfl,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,
    acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImagePairlisFirstConsCallReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImagePairlisFirstConsCallReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }

/-- The SAME CALL event derives240, true358, fresh queue and full common
resources. Neither a machine history nor a desired return word is supplied. -/
theorem fullCompile_pairlis_first_cons_call_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve ≤ reserve)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xe8 355 356) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePairlisFirstConsCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisFirstConsCallBeats before.bus.machine.arch))
        (fullImagePairlisFirstConsCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisFirstConsCallReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch ∧
    FullImageCallPre image semantic (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.ip = 240 ∧
    SectorLisp.X86.loadWord (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch .ss
      ((fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.regs .sp) = 358 ∧
    FullImageGcRecursiveEventQuiet before (fullImagePairlisFirstConsCallReturned profiles before) := by
  have run := fullCompile_pairlis_first_cons_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue quiet.cursor quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary
    quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_pairlis_first_cons_call_returned_core profiles before compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have common : FullImageCallPre image semantic (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch
      limit childReserve localEnvironment := by
    rw [fullImage_pairlis_first_cons_call_returned_arch]
    exact fullImage_pairlis_first_cons_call_resources compiled pre covered
  obtain ⟨entry,cursor,returnWord⟩ := fullImage_pairlis_first_cons_call_returned_entry profiles before quiet.entry
  exact ⟨run,core,common,entry,returnWord,fullImage_pairlis_first_cons_call_quiet profiles before quiet⟩

end SlispCompiler.Correctness
