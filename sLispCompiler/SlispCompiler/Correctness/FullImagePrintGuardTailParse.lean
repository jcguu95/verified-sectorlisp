import SlispCompiler.Correctness.FullImagePrintGuardCmpEvents
import SlispCompiler.Correctness.FullImageGcGuardTailParse

/- Actual native PRINT guard; shared loaded-byte CPU/GC event semantics are reused.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Successful assembly joins label10's six guard bytes and three skip bytes.
All speculative refill bytes used by the tail have actual compiler provenance. -/
theorem fullCompile_print_guard_tail_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target) :
    target+9 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (target+i))) = byte) := by
  obtain ⟨_,low⟩ := fullCompile_print_guard_code compiled code cs found
  obtain ⟨chosen,chosenFound,baseBound,skipBytes⟩ := fullCompile_nativePrintGuardSkipCode compiled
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
    simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
    have loaded := code ((target-image.layout.codeStart)+6+(i-6)) byte (same.trans selected)
    have address : image.layout.codeStart+((target-image.layout.codeStart)+6+(i-6)) = target+i := by omega
    rw [cs];simpa only [address] using loaded

theorem fullCompile_print_guard_tail_words {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+4)) = 0x0372 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+5)) = 0xe903 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+6)) = 0x03e9 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+7)) = 0x0003 ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+8))) = 0x00 := by
  obtain ⟨bound,loaded⟩ := fullCompile_print_guard_tail_code compiled code cs found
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

/-- Branch consumes an empty queue at even label10 and CMP-retained72 at odd
label10. Skip analogously consumes the naturally retainedE9 in the odd case. -/
theorem fullCompile_print_guard_tail_read {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardTailFetchEvents kind machine target) kind.bytes
      (fullImageGcGuardTailConsumed kind machine target) machine.arch.memory := by
  obtain ⟨bound,_⟩ := fullCompile_print_guard_tail_code compiled code cs found
  obtain ⟨word4,word5,word6,word7,low8⟩ := fullCompile_print_guard_tail_words compiled code cs found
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

def fullCompile_print_guard_tail_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10 = .ok target)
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
  read := fullCompile_print_guard_tail_read kind compiled code cs found queue next owner }

end SlispCompiler.Correctness
