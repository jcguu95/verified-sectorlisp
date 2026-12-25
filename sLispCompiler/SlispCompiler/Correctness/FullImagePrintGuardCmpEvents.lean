import SlispCompiler.Correctness.FullImagePrintGuardFreshEntry
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

/- Actual native PRINT guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Both instruction alignments share the same actual operand bus epoch and
CMP retirement. No successful parse or execution history is a premise. -/
theorem fullCompile_print_guard_cmp_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcGuardFetchEvents before.bus.machine (BitVec.ofNat 16 target))
        (fullImageGcReadEpochEvents (fullImageGcGuardCmpBeats before.bus.machine.arch))
        (fullImageGcGuardCmpBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before)) := by
  let cursor := BitVec.ofNat 16 target
  let parsed := fullCompile_print_guard_fresh_parsed compiled code cs found fresh next owner
  have dataArch : (fullImageGcGuardCmpData cursor before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> rfl
  have dataOwner : (fullImageGcGuardCmpData cursor before).bus.machine.busOwner = .cpu := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageGcGuardCmpData cursor before).bus before.inputs.hold = none := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision] using noGrant
  have response : BusAccess.RamStep (fullImageGcGuardCmpData cursor before).world
      (.readAlignedWord (.memory (fullImageGcGuardBoundaryAddress before.bus.machine.arch))
        (fullImageGcGuardBoundaryWord before.bus.machine.arch))
      (fullImageGcGuardCmpData cursor before).world := BusAccess.RamStep.readWord _ _
  have history := fullImageGcReadBeat_epoch (before := fullImageGcGuardCmpData cursor before)
    (inputs := before.inputs) rfl noReset dataOwner idle dataGrant (by rw [dataArch]; rfl) response
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageGcGuardCmpBeats before.bus.machine.arch))
      (fullImageGcGuardCmpBeats before.bus.machine.arch)
      (fullImageGcGuardCmpRetired profiles cursor before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle
      noAcknowledge none _ (fullImageGcGuardCmpData cursor before) (fullImageGcGuardCmpArch before.bus.machine.arch)
      rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageGcGuardDecoded.instruction
          (fullImageGcGuardCmpData cursor before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_guard_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageGcGuardCmpRetired profiles cursor before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_print_guard_cmp_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativePrintGuardBranchCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_step (nativePrintGuardLoaded_of_code baseBound (by simpa using four) code) cs entry


/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/
theorem fullCompile_print_guard_cmp_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target) :
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.bytes =
      (if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then [] else [0x72]) ∧
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then 4 else 5)) := by
  have frame := (fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullCompile_print_guard_code compiled code cs found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair := fullImageCode_word_bytes before.bus.machine (target+3) fixed (by omega)
  have byte := loaded 4 (0x72 : Byte) (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine
      ((BitVec.ofNat 16 target : Word)+1+2)) = 0x72 := by
    have cur : (BitVec.ofNat 16 target : Word)+1+2 = BitVec.ofNat 16 (target+3) := by
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 3
    rw [cur]
    exact pair.2.trans (by simpa only [Nat.add_assoc,show 3+1=4 by rfl] using byte)
  unfold fullImageGcGuardConsumed
  split
  · exact ⟨rfl,by
      change (BitVec.ofNat 16 target : Word)+2+2 = BitVec.ofNat 16 (target+4)
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 4⟩
  · exact ⟨by simpa only [fullImageFreshFourOddConsumed,high],by
      change (BitVec.ofNat 16 target : Word)+1+2+2 = BitVec.ofNat 16 (target+5)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 5⟩

end SlispCompiler.Correctness
