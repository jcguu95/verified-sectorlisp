import SlispCompiler.Correctness.FullImageGcMoveEventRefinement

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcMoveFreshEvents (machine : Machine) : List PrefetchBus.Event :=
  [.bus (.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 455)) 0x89)] ++
    fullImageGcPairEvents machine 456 0x89 0x00d7

/-- After a real control transfer the queue is empty at odd raw455.
Read its opcode from RAM, then the aligned raw456 word; retain the high byte. -/
def fullCompile_gc_move_fresh_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 455)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcPairConsumed machine 456 0x00d7) machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 455) (by decide) (by decide)
  have byte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 455) = 0x89 := by
    rw [cs]
    exact loaded 0 (by decide)
  let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory 0x89
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readByte (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 455)) 0x89]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readByte machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 455)
    rw [byte] at response
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.initialOdd (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory 0x89 owner
        (by simp [PrefetchBus.target,next,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment]) fresh
        (by simpa only [PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have queued : fetched.prefetch.bytes = [0x89] := by simp [fetched,PrefetchBus.appendOddByte,fresh]
  have cursor : fetched.prefetch.nextOffset = 456 := by simp [fetched,PrefetchBus.appendOddByte,next]
  let parsed := fullCompile_gc_prep_parsed (machine := fetched) .mov compiled runtime cs queued cursor owner
  exact {
    events := fullImageGcMoveFreshEvents machine
    bytes := [0x89,0xd7]
    decoded := FullImageGcPrepKind.decoded .mov
    actualParse := rfl
    exhausted := rfl
    read := PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
      machine.arch.memory _ _ _ fetch parsed.read }

theorem fullCompile_gc_move_fresh_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 455)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcMoveFreshEvents before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageGcPrepReturned .mov profiles before)) := by
  let parsed := fullCompile_gc_move_fresh_parsed compiled runtime cs fresh next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcPrepRetired .mov profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcPrepData .mov before)
      (fullImageGcPrepArch .mov before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageGcPrepData .mov before) before.inputs noReset)
      (fullImageGc_prep_action .mov profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcPrepRetired .mov profiles before) before.inputs canOperate boundary running decision epoch)

end SlispCompiler.Correctness
