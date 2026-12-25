import SlispCompiler.Correctness.FullImageRead9GuardFetchCmpEvents
import SlispCompiler.Correctness.FullImageGcGuardTailParse
import SlispCompiler.Correctness.FullImageGcGuardTailContinuation

/- Actual native READ9 guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Successful assembly joins label9's six guard bytes and three skip bytes.
All speculative refill bytes used by the tail have actual compiler provenance. -/
theorem fullCompile_read9_guard_tail_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) :
    target+9 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (target+i))) = byte) := by
  obtain ⟨_,low⟩ := fullCompile_read9_guard_code compiled code cs found
  obtain ⟨chosen,chosenFound,baseBound,skipBytes⟩ := fullCompile_nativeRead9GuardSkipCode compiled
  have same : chosen = target := by rw [found] at chosenFound; exact Except.ok.inj chosenFound.symm
  subst chosen
  have size := congrArg List.length skipBytes
  simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  rw [show ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) =
      ([0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8)) ++
      ([0xe9,0x03,0x00].map (BitVec.ofNat 8)) by rfl,List.getElem?_append] at selected
  simp only [List.length_map,List.length_cons,List.length_nil] at selected
  by_cases six : i < 6
  · simp only [six,ite_true] at selected
    exact low i byte selected
  · simp only [six,ite_false,List.map_cons,List.map_nil] at selected
    have bound : i-6 < 3 := by
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      simpa using inside
    have same := congrArg (fun bytes : List Byte => bytes[i-6]?) skipBytes
    simp only [List.getElem?_take,bound,↓reduceIte,List.getElem?_drop] at same
    have loaded := code ((target-image.layout.codeStart)+6+(i-6)) byte (same.trans selected)
    have address : image.layout.codeStart+((target-image.layout.codeStart)+6+(i-6)) = target+i := by omega
    rw [cs];simpa only [address] using loaded

theorem fullCompile_read9_guard_tail_words {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+4)) = 0x0372 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+5)) = 0xe903 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+6)) = 0x03e9 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+7)) = 0x0003 ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+8))) = 0x00 := by
  obtain ⟨bound,loaded⟩ := fullCompile_read9_guard_tail_code compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair (i : Nat) (inside : i < 8) :
      fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+i)) =
        BitVec.ofNat 16 ((([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i]'(by simpa using (show i < 9 by omega))).toNat+
          256*(([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i+1]'(by simpa using (show i+1 < 9 by omega))).toNat) := by
    have selected (j : Nat) (inside : j < 9) := loaded j _ (List.getElem?_eq_getElem inside)
    have bytes := fullImageCode_word_bytes machine (target+i) fixed (by omega)
    have low := bytes.1.trans (selected i (by omega))
    have high := bytes.2.trans (by simpa only [Nat.add_assoc] using selected (i+1) (by omega))
    have result := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+i)))
    rw [low,high] at result
    exact result.symm
  refine ⟨pair 4 (by decide),pair 5 (by decide),pair 6 (by decide),pair 7 (by decide),?_⟩
  exact (fullImageRam_read16_lowByte _ _).trans (loaded 8 0x00 (by decide))

/-- Branch consumes an empty queue at even label9 and CMP-retained72 at odd
label9. Skip analogously consumes the naturally retainedE9 in the odd case. -/
theorem fullCompile_read9_guard_tail_read {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardTailFetchEvents kind machine target) kind.bytes
      (fullImageGcGuardTailConsumed kind machine target) machine.arch.memory := by
  obtain ⟨bound,_⟩ := fullCompile_read9_guard_tail_code compiled code cs found
  obtain ⟨word4,word5,word6,word7,low8⟩ := fullCompile_read9_guard_tail_words compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  by_cases even : target % 2 = 0
  · have aligned (i : Nat) (inside : i < 9) (parity : i % 2 = 0) :
        fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+i)) = true := by
      rw [fullImageCode_alignment machine (target+i) fixed (by omega)]
      simp [Nat.add_mod,even,parity]
    cases kind with
    | branch =>
        simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,even,ite_true]
        have read := fullImage_fresh_two_read true machine (BitVec.ofNat 16 (target+4))
          (by simpa [even] using queue) (by simpa [even,FullImageGcGuardTailKind.offset] using next) owner
          (aligned 4 (by decide) (by decide))
        simpa only [FullImageGcGuardTailKind.bytes,word4,show BusAccess.lowByte (0x0372 : Word) = (0x72 : Byte) by rfl,show BusAccess.highByte (0x0372 : Word) = (0x03 : Byte) by rfl] using read
    | skip =>
        simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,even,ite_true]
        have cur : (BitVec.ofNat 16 (target+6) : Word)+2 = BitVec.ofNat 16 (target+8) :=
          (BitVec.ofNat_add_ofNat (target+6) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
        have read := fullImage_fresh_triple_read machine (BitVec.ofNat 16 (target+6))
          (by simpa [even] using queue) (by simpa [even,FullImageGcGuardTailKind.offset] using next) owner
          (aligned 6 (by decide) (by decide)) (by rw [cur]; exact aligned 8 (by decide) (by decide))
        simpa only [FullImageGcGuardTailKind.bytes,cur,word6,low8,show BusAccess.lowByte (0x03e9 : Word) = (0xe9 : Byte) by rfl,show BusAccess.highByte (0x03e9 : Word) = (0x03 : Byte) by rfl] using read
  · have parity : target % 2 = 1 := by omega
    have aligned (i : Nat) (inside : i < 9) (odd : i % 2 = 1) :
        fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+i)) = true := by
      rw [fullImageCode_alignment machine (target+i) fixed (by omega)]
      simp [Nat.add_mod,parity,odd]
    cases kind with
    | branch =>
        simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,even,ite_false]
        exact fullImageGc_queued_pair (by simpa [even,FullImageGcGuardTailKind.opcode] using queue)
          (by simpa [even,FullImageGcGuardTailKind.offset,Nat.add_assoc] using next) owner
          (aligned 5 (by decide) (by decide)) word5
    | skip =>
        simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,even,ite_false]
        have read := fullImage_queued_triple_read machine (BitVec.ofNat 16 (target+7)) 0xe9
          (by simpa [even,FullImageGcGuardTailKind.opcode] using queue)
          (by simpa [even,FullImageGcGuardTailKind.offset,Nat.add_assoc] using next) owner
          (aligned 7 (by decide) (by decide))
        simpa only [FullImageGcGuardTailKind.bytes,word7,show BusAccess.lowByte (0x0003 : Word) = (0x03 : Byte) by rfl,show BusAccess.highByte (0x0003 : Word) = (0x00 : Byte) by rfl] using read

def fullCompile_read9_guard_tail_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcGuardTailConsumed kind machine target)
      machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardTailFetchEvents kind machine target
  bytes := kind.bytes
  decoded := kind.decoded
  actualParse := fullImageGc_guard_tail_decode kind
  exhausted := rfl
  read := fullCompile_read9_guard_tail_read kind compiled code cs found queue next owner }

end SlispCompiler.Correctness

/- Actual native READ9 guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullCompile_read9_guard_tail_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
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
      (.ordinary (.instruction (fullImageGcGuardTailFetchEvents kind before.bus.machine target) [] [] before.inputs))
      (.ordinary (fullImageGcGuardTailReturned kind profiles target before)) := by
  let parsed := fullCompile_read9_guard_tail_parsed kind compiled code cs found queue next owner
  have dataArch : (fullImageGcGuardTailData kind target before).bus.machine.arch = before.bus.machine.arch := by
    cases kind <;> simp only [fullImageGcGuardTailData,fullImageGcGuardTailConsumed] <;> split <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageGcGuardTailRetired kind profiles target before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle
      noAcknowledge none [] (fullImageGcGuardTailData kind target before) (fullImageGcGuardTailArch kind before.bus.machine.arch)
      rfl (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none kind.length kind.instruction
          (fullImageGcGuardTailData kind target before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_guard_tail_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcGuardTailRetired kind profiles target before) before.inputs canOperate boundary running decision epoch)

/-- Core decoding uses each actual label9 slice; no label7 alias is assumed. -/
theorem fullCompile_read9_guard_tail_returned_core {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeRead9GuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_step (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeRead9GuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_step (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry


end SlispCompiler.Correctness
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_read9_guard_tail_returned_cpu {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  cases kind with
  | branch =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeRead9GuardBranchCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_label6_guardBranch_cpu (nativeConsGuardBranchLoaded_of_code baseBound bytes code) cs entry
  | skip =>
      obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeRead9GuardSkipCode compiled
      have same : selected = target := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
      subst selected
      exact nativeCons_guardSkip_cpu (nativeConsGuardSkipLoaded_of_code baseBound bytes code) cs entry


end SlispCompiler.Correctness

/- Actual native READ9 guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The non-taken JC preserves the real queue; skip consumes its retainedE9
or refills afresh, then flushes. Both Core steps and all resource frames refer
to the SAME two-instruction event witness. -/
theorem fullCompile_read9_guard_tail2_cpu_event_execution {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if target % 2 = 0 then [] else [0x72])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+4+(if target % 2 = 0 then 0 else 1)))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+4))
    (noCarry : before.bus.machine.arch.flags.carry = false)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcGuardTailArch .skip (fullImageGcGuardTailArch .branch before.bus.machine.arch) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.world = before.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 (target+12) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  let middle := fullImageGcGuardTailReturned .branch profiles target before
  let final := fullImageGcGuardTailReturned .skip profiles target middle
  have branch := fullCompile_read9_guard_tail_event_step (before := before) .branch profiles haltProfile waitProfile
    compiled code cs found queue next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have branchCore := fullCompile_read9_guard_tail_returned_cpu .branch profiles before compiled code cs found entry
  obtain ⟨regsEquation,segmentsEquation,memoryEquation,flagsEquation,worldEquation,inputsEquation⟩ :=
    fullImageGc_guard_tail_returned_frame .branch profiles target before
  obtain ⟨ownerEquation,middleRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,middleUnlocked,nmiEquation⟩ :=
    fullImageGc_guard_tail_returned_control .branch profiles target before
  obtain ⟨middleQueue,middleCursor⟩ := fullImageGc_guard_branch_returned_queue profiles target before noCarry
  have middleIp := fullImageGc_guard_branch_returned_ip profiles target before entry noCarry
  have middleCode : CodeBytesLoaded image middle.bus.machine.arch := by
    intro offset byte member; rw [memoryEquation]; exact code offset byte member
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment :=
    (congrFun segmentsEquation .cs).trans cs
  have middleNext : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+6+(if target % 2 = 0 then 0 else 1)) := by
    by_cases even : target % 2 = 0 <;> simpa [even,Nat.add_assoc] using middleCursor
  have middleReset : middle.inputs.reset = false := by rw [inputsEquation]; exact noReset
  have middleIntr : middle.inputs.intr = false := by rw [inputsEquation]; exact noIntr
  have middleTrap : middle.bus.machine.arch.flags.trap = false := (congrArg (fun flags => flags.trap) flagsEquation).trans noTrap
  have middleGrant := fullImageGc_guard_tail_returned_noGrant .branch profiles target before unlocked noGrant
  have middleDecision := fullImageGc_guard_tail_returned_decision .branch profiles target before noNmi noIntr noTrap
  have skip := fullCompile_read9_guard_tail_event_step (before := middle) .skip profiles haltProfile waitProfile
    compiled middleCode middleCs found middleQueue middleNext (ownerEquation.trans owner) platform
    (worldEquation.trans memoryEquation.symm) middleRunning middleReset (resetEquation.trans previousReset)
    (boundaryEquation.trans boundary) (idleEquation.trans idle) (ackEquation.trans noAcknowledge) middleDecision
  have skipCore := fullCompile_read9_guard_tail_returned_cpu .skip profiles middle compiled middleCode middleCs found middleIp
  obtain ⟨finalRegs,finalSegments,finalMemory,finalFlags,finalWorld,finalInputs⟩ :=
    fullImageGc_guard_tail_returned_frame .skip profiles target middle
  obtain ⟨finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi⟩ :=
    fullImageGc_guard_tail_returned_control .skip profiles target middle
  obtain ⟨finalQueue,finalCursor⟩ := fullImageGc_guard_skip_returned_queue profiles target middle
  have finalIp := fullImageGc_guard_skip_returned_ip profiles target middle middleIp
  have finalArch : final.bus.machine.arch = fullImageGcGuardTailArch .skip (fullImageGcGuardTailArch .branch before.bus.machine.arch) := by
    rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_returned_arch]
  have finalGrant := fullImageGc_guard_tail_returned_noGrant .skip profiles target middle middleUnlocked middleGrant
  have finalDecision := fullImageGc_guard_tail_returned_decision .skip profiles target middle (nmiEquation.trans noNmi) middleIntr middleTrap
  have finalReturn := (fullImageGc_guard_tail_returned_return_word .skip profiles target middle).trans
    (fullImageGc_guard_tail_returned_return_word .branch profiles target before)
  have finalCallers (offset : Word) := (fullImageGc_guard_tail_returned_stack_word .skip profiles target middle offset).trans
    (fullImageGc_guard_tail_returned_stack_word .branch profiles target before offset)
  exact ⟨final,_,RunControl.Steps.next branch (RunControl.Steps.next skip (.refl _)),
    .succ branchCore (.succ skipCore (.zero _)),finalArch,finalRegs.trans regsEquation,
    finalSegments.trans segmentsEquation,finalMemory.trans memoryEquation,finalFlags.trans flagsEquation,
    finalWorld.trans memoryEquation,finalInputs.trans inputsEquation,finalQueue,finalCursor.trans (by
      change middle.bus.machine.arch.ip+3+3 = BitVec.ofNat 16 (target+12)
      rw [middleIp,BitVec.add_assoc]
      exact (BitVec.ofNat_add_ofNat (target+6) 6).trans (congrArg (BitVec.ofNat 16) (by omega))),
    finalIp,finalReturn,finalCallers,finalOwner.trans (ownerEquation.trans owner),finalRunning,
    finalReset.trans (resetEquation.trans previousReset),finalBoundary.trans (boundaryEquation.trans boundary),
    finalIdle.trans (idleEquation.trans idle),finalAck.trans (ackEquation.trans noAcknowledge),finalUnlocked,
    finalNmi.trans (nmiEquation.trans noNmi),(congrArg (fun flags => flags.trap) finalFlags).trans middleTrap,
    finalGrant,finalDecision⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_code

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_words

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_read

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_event_step

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_returned_core

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail_returned_cpu

#print axioms SlispCompiler.Correctness.fullCompile_read9_guard_tail2_cpu_event_execution
