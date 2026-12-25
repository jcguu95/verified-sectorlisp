import SlispCompiler.Correctness.FullImageGcRepExecution
import SlispCompiler.Correctness.FullImageGcMoveSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGcRepStarted_quiet {before : InputControl.State Memory}
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noReset : before.inputs.reset = false)
    (coherent : before.world = before.bus.machine.arch.memory)
    (forward : before.bus.machine.arch.flags.direction = false)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    FullImageGcRepQuiet (fullImageGcRepStarted before) := by
  refine ⟨owner,idle,noAcknowledge,?_,noReset,coherent,forward,rfl,rfl,rfl,rfl,decision⟩
  simpa only [BusControl.grantDecision,fullImageGcRepStarted,RepeatControl.start,
    ExecutionData.beginInstruction,ExecutionData.hasLock,List.any_cons,List.any_nil,
    Bool.or_false,fullImageGcRepConsumed] using noGrant

/-- For every actual compiled image, raw463 REP MOVSB has a complete legal
general-model event execution matching the compiler's shared architectural
step. It constructs the fresh prefetch, every RAM epoch, REP retirement and
export under explicit current environment/control conditions. No successful
history or arbitrary final machine is an input. Per-beat prefetch microclock
refinement and the other compiler instruction families remain separate work. -/
theorem fullCompile_gc_rep_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 463)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (cursor : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (forward : before.bus.machine.arch.flags.direction = false) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary out) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch ∧
      out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch ∧
      out.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch.bytes = [0x89] ∧
      out.bus.machine.prefetch.nextOffset = 466 ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary := by
  obtain ⟨startStep,_,_,_,_,_,_,_,_,_⟩ := fullCompile_gc_rep_started profiles haltProfile
    waitProfile compiled runtime cs entry fresh cursor owner platform coherent running noReset
    previousReset boundary idle noAcknowledge decision
  have quiet := fullImageGcRepStarted_quiet owner idle noAcknowledge noGrant noReset coherent forward decision
  obtain ⟨out,events,trace,arch,world,inputs,prefetch,outIdle,outAcknowledge,outBoundary⟩ :=
    fullImageGcRep_execution profiles haltProfile waitProfile platform quiet rfl
  have archOut : out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch := by
    rw [SectorLisp.X86.execute_repMovsb]
    exact arch
  have worldOut : out.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory := by
    rw [SectorLisp.X86.execute_repMovsb]
    exact world
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch := by
    rw [archOut]
    exact fullImageGcOriginal_core_step
      (fullCompile_gcCall_originalWindow compiled runtime (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix; rfl)
  exact ⟨out,_,RunControl.Steps.next startStep trace,core,archOut,worldOut,inputs,
    congrArg PrefetchQueue.bytes prefetch,congrArg PrefetchQueue.nextOffset prefetch,
    outIdle,outAcknowledge,outBoundary⟩

end SlispCompiler.Correctness
