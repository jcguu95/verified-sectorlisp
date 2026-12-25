import SlispCompiler.Correctness.FullImageRead9GuardProvenance
import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.PrintNativeProvenance
import SlispCompiler.Correctness.FullImageConsCpuCertificates

/- Actual native reader guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Successful assembly supplies all guard bytes and the no-wrap bound. -/
theorem fullImage_reader_guard_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) :
    target+6 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03].map
        (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (target+i))) = byte) := by
  obtain ⟨baseBound,nine⟩ := window
  have bytes : (image.code.drop (target-image.layout.codeStart)).take 6 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8) := by
    simpa [List.take_take] using congrArg (List.take 6) nine
  have size := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have bound : i < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  simp only [List.map_cons,List.map_nil] at selected
  have same := congrArg (fun bytes : List Byte => bytes[i]?) bytes
  simp only [List.getElem?_take,bound,↓reduceIte,List.getElem?_drop] at same
  have loaded := code ((target-image.layout.codeStart)+i) byte (same.trans selected)
  have address : image.layout.codeStart+((target-image.layout.codeStart)+i) = target+i := by omega
  rw [cs]
  simpa only [address] using loaded

/-- No queue byte is assumed: both instruction alignments are read from
actual RAM words/bytes supplied by the compiler's native-code view. -/
theorem fullImage_reader_guard_fresh_read {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)) [0x3b,0x26,0xfc,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullImage_reader_guard_code compiled code cs window
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have byte (i : Nat) (inside : i < 6) :
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
        (BitVec.ofNat 16 (target+i))) =
        ([0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8))[i] :=
    loaded i _ (List.getElem?_eq_getElem inside)
  have pair0 := fullImageCode_word_bytes machine target fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (target+1) fixed (by omega)
  have pair2 := fullImageCode_word_bytes machine (target+2) fixed (by omega)
  have pair3 := fullImageCode_word_bytes machine (target+3) fixed (by omega)
  have low0 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x3b := by
    simpa [Nat.add_zero] using pair0.1.trans (byte 0 (by decide))
  have high0 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x26 :=
    pair0.2.trans (byte 1 (by decide))
  have low1 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0x26 :=
    pair1.1.trans (byte 1 (by decide))
  have high1 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0xfc := by
    simpa [Nat.add_assoc] using pair1.2.trans (byte 2 (by decide))
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+2))) = 0xfc :=
    pair2.1.trans (byte 2 (by decide))
  have high2 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+2))) = 0xff := by
    simpa [Nat.add_assoc] using pair2.2.trans (byte 3 (by decide))
  have low3 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+3))) = 0xff :=
    pair3.1.trans (byte 3 (by decide))
  have cur1 : (BitVec.ofNat 16 target : Word)+1 = BitVec.ofNat 16 (target+1) := BitVec.ofNat_add_ofNat target 1
  have cur2 : (BitVec.ofNat 16 target : Word)+2 = BitVec.ofNat 16 (target+2) := BitVec.ofNat_add_ofNat target 2
  have cur3 : (BitVec.ofNat 16 target : Word)+1+2 = BitVec.ofNat 16 (target+3) := by
    rw [cur1]
    exact (BitVec.ofNat_add_ofNat (target+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  have cur12 : (BitVec.ofNat 16 (target+1) : Word)+2 = BitVec.ofNat 16 (target+3) :=
    (BitVec.ofNat_add_ofNat (target+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  by_cases aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 target) = true
  · simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,aligned,ite_true]
    have even : target % 2 = 0 := by
      rw [fullImageCode_alignment machine target fixed (by omega)] at aligned
      exact of_decide_eq_true aligned
    have aligned2 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+2) = true := by
      rw [cur2,fullImageCode_alignment machine (target+2) fixed (by omega)]
      simp [even]
    have read := fullImage_fresh_four_even_read machine (BitVec.ofNat 16 target) fresh next owner aligned aligned2
    simpa only [cur2,low0,high0,low2,high2] using read
  · have odd : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 target) = false := Bool.eq_false_iff.mpr aligned
    simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,odd,Bool.false_eq_true,ite_false]
    have parity : target % 2 = 1 := by
      rw [fullImageCode_alignment machine target fixed (by omega)] at odd
      have n := of_decide_eq_false odd
      omega
    have aligned1 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+1) = true := by
      rw [cur1,fullImageCode_alignment machine (target+1) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have aligned3 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+1+2) = true := by
      rw [cur3,fullImageCode_alignment machine (target+3) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have first : fullImageFreshFourOddByte machine (BitVec.ofNat 16 target) = 0x3b := by
      simpa [fullImageFreshFourOddByte] using byte 0 (by decide)
    have read := fullImage_fresh_four_odd_read machine (BitVec.ofNat 16 target) fresh next owner odd aligned1 aligned3
    simpa only [cur3,cur1,cur12,first,low1,high1,low3] using read

def fullImage_reader_guard_fresh_parsed {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)
  bytes := [0x3b,0x26,0xfc,0xff]
  decoded := fullImageGcGuardDecoded
  actualParse := fullImageGc_guard_decode
  exhausted := rfl
  read := fullImage_reader_guard_fresh_read compiled code cs window fresh next owner }

end SlispCompiler.Correctness

/- Actual native reader guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Both instruction alignments share the same actual operand bus epoch and
CMP retirement. No successful parse or execution history is a premise. -/
theorem fullImage_reader_guard_cmp_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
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
  let parsed := fullImage_reader_guard_fresh_parsed compiled code cs window fresh next owner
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

theorem fullImage_reader_guard_cmp_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (_compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨baseBound,bytes⟩ := window
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_step (nativePrintGuardLoaded_of_code baseBound (by simpa using four) code) cs entry


/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/
theorem fullImage_reader_guard_cmp_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) :
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.bytes =
      (if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then [] else [0x72]) ∧
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then 4 else 5)) := by
  have frame := (fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullImage_reader_guard_code compiled code cs window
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
  · exact ⟨by simp only [fullImageFreshFourOddConsumed,high],by
      change (BitVec.ofNat 16 target : Word)+1+2+2 = BitVec.ofNat 16 (target+5)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 5⟩

end SlispCompiler.Correctness
/- Actual native reader guard CPU certificates with shared generic loaded-byte proofs.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_reader_guard_cmp_returned_cpu {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (_compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨baseBound,bytes⟩ := window
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_cpu (nativePrintGuardLoaded_of_code baseBound (by simpa using four) code) cs entry


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_code

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_fresh_read

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_cmp_event_step

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_cmp_returned_core

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_cmp_returned_queue

#print axioms SlispCompiler.Correctness.fullImage_reader_guard_cmp_returned_cpu
