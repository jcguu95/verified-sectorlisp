import SlispCompiler.Correctness.FullImageGcQueuedPair

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Start from the F3 retained by the preceding CMP, without dropping or
reinitializing the real queue. All parse/read premises are constructed. -/
theorem fullCompile_gc_rep_queued_started {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xf3])
    (next : before.bus.machine.prefetch.nextOffset = 464) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.repeatStarted (fullImageGcPairEvents before.bus.machine 464 0xf3 0x89a4))
      (.repeating (fullImageGcRepStarted before)) := by
  let parsed := fullCompile_gc_rep_queued_prefetch compiled runtime cs queued next owner
  have started : RepeatControl.Start environment.platform before.bus before.world before.inputs
      (fullImageGcPairEvents before.bus.machine 464 0xf3 0x89a4) (fullImageGcRepStarted before) := by
    rw [platform,coherent]
    simpa only [parsed,fullCompile_gc_rep_queued_prefetch,fullImageGcRepDecoded,
      fullImageGcRepStarted,coherent] using
      (RepeatControl.Start.parsed before.bus.machine (fullImageGcRepConsumed before.bus.machine)
        before.bus.machine.arch.memory before.bus.machine.arch.memory before.inputs parsed
        { before.bus with machine := fullImageGcRepConsumed before.bus.machine }
        .movs .byte .f3 running noReset rfl idle noAcknowledge rfl rfl
        (by change assessPrefixes [.repeat .f3] ≠ .repeatedClass; decide) decision)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.repeatStarted before (fullImageGcRepStarted before) _ canOperate boundary started

/-- The actual queued-prefix collector entry has a complete general-model
event execution matching the real shared architectural step. The preceding
CMP's pair-fetch theorem supplies the queue value and cursor; no empty-queue
reset is inserted to make the bridge work. -/
theorem fullCompile_gc_rep_queued_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 463)
    (queued : before.bus.machine.prefetch.bytes = [0xf3])
    (next : before.bus.machine.prefetch.nextOffset = 464) (owner : before.bus.machine.busOwner = .cpu)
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
  have startStep := fullCompile_gc_rep_queued_started profiles haltProfile waitProfile compiled runtime cs
    queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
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
