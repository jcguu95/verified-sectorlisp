import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageGcPatchFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageGcGuardTailKind where
  | branch | skip
  deriving DecidableEq

namespace FullImageGcGuardTailKind
def offset : FullImageGcGuardTailKind → Nat | .branch => 4 | .skip => 6
def length : FullImageGcGuardTailKind → Nat | .branch => 2 | .skip => 3
def opcode : FullImageGcGuardTailKind → Byte | .branch => 0x72 | .skip => 0xe9
def bytes : FullImageGcGuardTailKind → List Byte | .branch => [0x72,0x03] | .skip => [0xe9,0x03,0x00]
def instruction : FullImageGcGuardTailKind → Instruction
  | .branch => .conditionalJump .b 3
  | .skip => .jumpNear (.relative 3)
def coreInstruction : FullImageGcGuardTailKind → SectorLisp.X86.RuntimeCore.Instruction
  | .branch => nativeConsGuardBranchInstruction
  | .skip => nativeConsGuardSkipInstruction
def decoded (kind : FullImageGcGuardTailKind) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := kind.instruction
  formValid := by cases kind <;> trivial
  length := kind.length
  remaining := [] }
end FullImageGcGuardTailKind

theorem fullImageGc_guard_tail_decode (kind : FullImageGcGuardTailKind) :
    decode kind.bytes = .ok kind.decoded := by cases kind <;> rfl

def fullImageGcGuardTailConsumed (kind : FullImageGcGuardTailKind) (machine : Machine) (target : Nat) : Machine :=
  match kind with
  | .branch => if target % 2 = 0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (target+4))
      else fullImageGcPairConsumed machine (BitVec.ofNat 16 (target+5)) 0xe903
  | .skip => if target % 2 = 0 then fullImageFreshTripleConsumed machine (BitVec.ofNat 16 (target+6))
      else fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (target+7))

def fullImageGcGuardTailFetchEvents (kind : FullImageGcGuardTailKind) (machine : Machine) (target : Nat) : List PrefetchBus.Event :=
  match kind with
  | .branch => if target % 2 = 0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 (target+4))
      else fullImageGcPairEvents machine (BitVec.ofNat 16 (target+5)) 0x72 0xe903
  | .skip => if target % 2 = 0 then fullImageFreshTripleEvents machine (BitVec.ofNat 16 (target+6))
      else fullImageQueuedTripleEvents machine (BitVec.ofNat 16 (target+7)) 0xe9

/-- All words used by the successful tail are reconstructed from the actual
compiler RAM bytes; the last even refill's unused high byte is unrestricted. -/
theorem fullCompile_gc_guard_tail_words {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+4)) = 0x0372 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+5)) = 0xe903 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+6)) = 0x03e9 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+7)) = 0x0003 ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+8))) = 0x00 := by
  obtain ⟨bound,loaded⟩ := fullCompile_gc_guard_code compiled code cs found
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

/-- Branch consumes an empty queue at even label7 and CMP-retained72 at odd
label7. Skip analogously consumes the naturally retainedE9 in the odd case. -/
theorem fullCompile_gc_guard_tail_read {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+kind.offset+(if target % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardTailFetchEvents kind machine target) kind.bytes
      (fullImageGcGuardTailConsumed kind machine target) machine.arch.memory := by
  obtain ⟨bound,_⟩ := fullCompile_gc_guard_code compiled code cs found
  obtain ⟨word4,word5,word6,word7,low8⟩ := fullCompile_gc_guard_tail_words compiled code cs found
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

def fullCompile_gc_guard_tail_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (kind : FullImageGcGuardTailKind) (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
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
  read := fullCompile_gc_guard_tail_read kind compiled code cs found queue next owner }

end SlispCompiler.Correctness
