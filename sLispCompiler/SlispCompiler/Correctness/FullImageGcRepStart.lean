import SlispCompiler.Correctness.FullImageGcRepPrefetch

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcRepStarted (before : InputControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.start
    { before.bus with machine := fullImageGcRepConsumed before.bus.machine }
    before.world before.inputs [.repeat .f3] 2 .movs .byte .f3

/-- The general event dispatcher starts the compiler's real REP controller,
preserving the current architectural state and the next instruction's queued
opcode. The platform is explicitly RAM-only and the boundary has no recognized
interrupt. This establishes start, not completion or clock-level fetch timing. -/
theorem fullCompile_gc_rep_started {text : String} {image : Image}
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
    (world : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.repeatStarted fullImageGcRepFetchEvents) (.repeating (fullImageGcRepStarted before)) ∧
    (fullImageGcRepStarted before).bus.machine.arch = before.bus.machine.arch ∧
    (fullImageGcRepStarted before).bus.machine.prefetch.bytes = [0x89] ∧
    (fullImageGcRepStarted before).bus.machine.prefetch.nextOffset = 466 ∧
    (fullImageGcRepStarted before).world = before.world ∧
    (fullImageGcRepStarted before).inputs = before.inputs ∧
    (fullImageGcRepStarted before).phase = .iteration ∧
    (fullImageGcRepStarted before).context.operation = .movs ∧
    (fullImageGcRepStarted before).context.width = .byte ∧
    (fullImageGcRepStarted before).context.repeatKind = .f3 := by
  let parsed := fullCompile_gc_rep_prefetch compiled runtime cs entry fresh cursor owner
  have started : RepeatControl.Start environment.platform before.bus before.world
      before.inputs fullImageGcRepFetchEvents (fullImageGcRepStarted before) := by
    rw [platform,world]
    simpa only [parsed,fullCompile_gc_rep_prefetch,fullImageGcRepDecoded,
      fullImageGcRepStarted,world] using
      (RepeatControl.Start.parsed before.bus.machine
        (fullImageGcRepConsumed before.bus.machine) before.bus.machine.arch.memory
        before.bus.machine.arch.memory before.inputs
        parsed { before.bus with machine := fullImageGcRepConsumed before.bus.machine }
        .movs .byte .f3 running noReset rfl idle noAcknowledge rfl rfl
        (by change assessPrefixes [.repeat .f3] ≠ .repeatedClass; decide) decision)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact ⟨RunControl.Step.repeatStarted before (fullImageGcRepStarted before)
    fullImageGcRepFetchEvents canOperate boundary started,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SlispCompiler.Correctness
