import SlispCompiler.Correctness.FullImageGcCallerPreludeEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCaller4Returned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  fullImageGcCallReturned profiles (fullImageGcCallerPrelude3Returned profiles before)

/-- The complete raw448..452 prelude is one actual event execution. Its
stack slot455 and raw304 empty queue come from the decoded CALL. -/
theorem fullCompile_gc_caller4_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 448)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 448)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcCall4 before.bus.machine.arch ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.bus.machine.arch.ip = 304 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 455 ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  let middle := fullImageGcCallerPrelude3Returned profiles before
  let final := fullImageGcCallReturned profiles middle
  obtain ⟨events,trace,core,arch,queue,cursor,middleEntry,inputs,world,runtimeMiddle,
    grantMiddle,decisionMiddle⟩ := fullCompile_gc_caller_prelude3_event_execution
      profiles haltProfile waitProfile compiled runtime cs entry fresh next owner platform coherent
      running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have callStep := fullCompile_gc_call_event_step (before := middle)
    profiles haltProfile waitProfile compiled runtimeMiddle cs queue cursor owner platform rfl rfl
    noReset previousReset boundary idle noAcknowledge decisionMiddle grantMiddle
  have callCore := fullCompile_gc_call_returned_core profiles middle compiled runtimeMiddle cs middleEntry
  have finalArch : final.bus.machine.arch = SectorLisp.X86.gcCall4 before.bus.machine.arch := by
    change fullImageGcCallArch middle.bus.machine.arch = _
    rw [arch]; rfl
  have entered := fullImageGc_call_returned_entry profiles middle middleEntry
  have grantFinal := fullImageGcCallReturned_noGrant profiles middle rfl grantMiddle
  have decisionFinal := fullImageGcCallReturned_decision profiles middle noNmi noIntr noTrap
  refine ⟨final,_,RunControl.steps_trans trace (RunControl.Steps.next callStep (.refl _)),
    fullImageGcArchitectureCore_steps_trans core (.succ callCore (.zero _)),finalArch,
    rfl,rfl,rfl,entered.2.1,entered.1,entered.2.2,?_,rfl,?_,?_,?_,?_,rfl,?_,?_,grantFinal,decisionFinal⟩
  · exact owner
  · exact previousReset
  · exact boundary
  · exact idle
  · exact noAcknowledge
  · exact noNmi
  · exact noTrap

end SlispCompiler.Correctness
