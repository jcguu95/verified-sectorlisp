import SlispCompiler.Correctness.FullImageFreshTwoRead
import SlispCompiler.Correctness.FullImageConsHeapFreshEntry
import SlispCompiler.Correctness.FullImageGcPatchFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageConsHeapTailKind where
  | branch | skip
  deriving DecidableEq

namespace FullImageConsHeapTailKind
def offset : FullImageConsHeapTailKind → Nat | .branch => 4 | .skip => 6
def length : FullImageConsHeapTailKind → Nat | .branch => 2 | .skip => 3
def opcode : FullImageConsHeapTailKind → Byte | .branch => 0x77 | .skip => 0xe9
def bytes : FullImageConsHeapTailKind → List Byte | .branch => [0x77,0x03] | .skip => [0xe9,0x03,0x00]
def instruction : FullImageConsHeapTailKind → Instruction
  | .branch => .conditionalJump .a 3
  | .skip => .jumpNear (.relative 3)
def coreInstruction : FullImageConsHeapTailKind → SectorLisp.X86.RuntimeCore.Instruction
  | .branch => nativeConsHeapBranchInstruction
  | .skip => nativeConsGuardSkipInstruction
def decoded (kind : FullImageConsHeapTailKind) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := kind.instruction
  formValid := by cases kind <;> trivial
  length := kind.length
  remaining := [] }
end FullImageConsHeapTailKind

theorem fullImageCons_heap_tail_decode (kind : FullImageConsHeapTailKind) :
    decode kind.bytes = .ok kind.decoded := by cases kind <;> rfl

def fullImageConsHeapTailConsumed (kind : FullImageConsHeapTailKind) (machine : Machine) (target : Nat) : Machine :=
  match kind with
  | .branch => if target % 2 = 0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (target+4))
      else fullImageGcPairConsumed machine (BitVec.ofNat 16 (target+5)) 0xe903
  | .skip => if target % 2 = 0 then fullImageFreshTripleConsumed machine (BitVec.ofNat 16 (target+6))
      else fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (target+7))

def fullImageConsHeapTailFetchEvents (kind : FullImageConsHeapTailKind) (machine : Machine) (target : Nat) : List PrefetchBus.Event :=
  match kind with
  | .branch => if target % 2 = 0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 (target+4))
      else fullImageGcPairEvents machine (BitVec.ofNat 16 (target+5)) 0x77 0xe903
  | .skip => if target % 2 = 0 then fullImageFreshTripleEvents machine (BitVec.ofNat 16 (target+6))
      else fullImageQueuedTripleEvents machine (BitVec.ofNat 16 (target+7)) 0xe9

/-- Heap CMP and the speculative following JA byte come from native label6. -/
theorem fullCompile_cons_heap_tail_code {text : String} {image : Image}
    {machine : Machine} {target start : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12) :
    start+9 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (start+i))) = byte) := by
  obtain ⟨chosen,overflow,chosenFound,overflowFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapBranchCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  have six := congrArg (List.take 9) bytes
  simp only [List.take_take] at six
  change (image.code.drop ((target-image.layout.codeStart)+12)).take 9 =
    [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff,
     BitVec.ofNat 8 0x77,BitVec.ofNat 8 0x03,BitVec.ofNat 8 0xe9,BitVec.ofNat 8 0x03,BitVec.ofNat 8 0x00] at six
  have size := congrArg List.length six
  simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have bound : i < 9 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1;simpa using inside
  simp only [List.map_cons,List.map_nil] at selected
  have same := congrArg (fun bytes : List Byte => bytes[i]?) six
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have loaded := code ((target-image.layout.codeStart)+12+i) byte same
  have address : image.layout.codeStart+((target-image.layout.codeStart)+12+i) = start+i := by omega
  rw [cs];simpa only [address] using loaded

/-- All words used by the successful tail are reconstructed from the actual
compiler RAM bytes; the last even refill's unused high byte is unrestricted. -/
theorem fullCompile_cons_heap_tail_words {text : String} {image : Image} {machine : Machine} {target start : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+4)) = 0x0377 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+5)) = 0xe903 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+6)) = 0x03e9 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+7)) = 0x0003 ∧
    BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+8))) = 0x00 := by
  obtain ⟨bound,loaded⟩ := fullCompile_cons_heap_tail_code compiled code cs found location
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair (i : Nat) (inside : i < 8) :
      fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+i)) =
        BitVec.ofNat 16 ((([0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i]'(by simpa using (show i < 9 by omega))).toNat+
          256*(([0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i+1]'(by simpa using (show i+1 < 9 by omega))).toNat) := by
    have selected (j : Nat) (inside : j < 9) := loaded j _ (List.getElem?_eq_getElem inside)
    have bytes := fullImageCode_word_bytes machine (start+i) fixed (by omega)
    have low := bytes.1.trans (selected i (by omega))
    have high := bytes.2.trans (by simpa only [Nat.add_assoc] using selected (i+1) (by omega))
    have result := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+i)))
    rw [low,high] at result
    exact result.symm
  refine ⟨pair 4 (by decide),pair 5 (by decide),pair 6 (by decide),pair 7 (by decide),?_⟩
  exact (fullImageRam_read16_lowByte _ _).trans (loaded 8 0x00 (by decide))

/-- Branch consumes an empty queue at even heap CMP start and CMP-retained72 at odd
heap CMP start. Skip analogously consumes the naturally retainedE9 in the odd case. -/
theorem fullCompile_cons_heap_tail_read {text : String} {image : Image} {machine : Machine} {target start : Nat}
    (kind : FullImageConsHeapTailKind) (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (queue : machine.prefetch.bytes = if start % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (start+kind.offset+(if start % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageConsHeapTailFetchEvents kind machine start) kind.bytes
      (fullImageConsHeapTailConsumed kind machine start) machine.arch.memory := by
  obtain ⟨bound,_⟩ := fullCompile_cons_heap_tail_code compiled code cs found location
  obtain ⟨word4,word5,word6,word7,low8⟩ := fullCompile_cons_heap_tail_words compiled code cs found location
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  by_cases even : start % 2 = 0
  · have aligned (i : Nat) (inside : i < 9) (parity : i % 2 = 0) :
        fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (start+i)) = true := by
      rw [fullImageCode_alignment machine (start+i) fixed (by omega)]
      simp [Nat.add_mod,even,parity]
    cases kind with
    | branch =>
        simp only [fullImageConsHeapTailFetchEvents,fullImageConsHeapTailConsumed,even,ite_true]
        have read := fullImage_fresh_two_read true machine (BitVec.ofNat 16 (start+4))
          (by simpa [even] using queue) (by simpa [even,FullImageConsHeapTailKind.offset] using next) owner
          (aligned 4 (by decide) (by decide))
        simpa only [FullImageConsHeapTailKind.bytes,word4,show BusAccess.lowByte (0x0377 : Word) = (0x77 : Byte) by rfl,show BusAccess.highByte (0x0377 : Word) = (0x03 : Byte) by rfl] using read
    | skip =>
        simp only [fullImageConsHeapTailFetchEvents,fullImageConsHeapTailConsumed,even,ite_true]
        have cur : (BitVec.ofNat 16 (start+6) : Word)+2 = BitVec.ofNat 16 (start+8) :=
          (BitVec.ofNat_add_ofNat (start+6) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
        have read := fullImage_fresh_triple_read machine (BitVec.ofNat 16 (start+6))
          (by simpa [even] using queue) (by simpa [even,FullImageConsHeapTailKind.offset] using next) owner
          (aligned 6 (by decide) (by decide)) (by rw [cur]; exact aligned 8 (by decide) (by decide))
        simpa only [FullImageConsHeapTailKind.bytes,cur,word6,low8,show BusAccess.lowByte (0x03e9 : Word) = (0xe9 : Byte) by rfl,show BusAccess.highByte (0x03e9 : Word) = (0x03 : Byte) by rfl] using read
  · have parity : start % 2 = 1 := by omega
    have aligned (i : Nat) (inside : i < 9) (odd : i % 2 = 1) :
        fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (start+i)) = true := by
      rw [fullImageCode_alignment machine (start+i) fixed (by omega)]
      simp [Nat.add_mod,parity,odd]
    cases kind with
    | branch =>
        simp only [fullImageConsHeapTailFetchEvents,fullImageConsHeapTailConsumed,even,ite_false]
        exact fullImageGc_queued_pair (by simpa [even,FullImageConsHeapTailKind.opcode] using queue)
          (by simpa [even,FullImageConsHeapTailKind.offset,Nat.add_assoc] using next) owner
          (aligned 5 (by decide) (by decide)) word5
    | skip =>
        simp only [fullImageConsHeapTailFetchEvents,fullImageConsHeapTailConsumed,even,ite_false]
        have read := fullImage_queued_triple_read machine (BitVec.ofNat 16 (start+7)) 0xe9
          (by simpa [even,FullImageConsHeapTailKind.opcode] using queue)
          (by simpa [even,FullImageConsHeapTailKind.offset,Nat.add_assoc] using next) owner
          (aligned 7 (by decide) (by decide))
        simpa only [FullImageConsHeapTailKind.bytes,word7,show BusAccess.lowByte (0x0003 : Word) = (0x03 : Byte) by rfl,show BusAccess.highByte (0x0003 : Word) = (0x00 : Byte) by rfl] using read

def fullCompile_cons_heap_tail_parsed {text : String} {image : Image} {machine : Machine} {target start : Nat}
    (kind : FullImageConsHeapTailKind) (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (queue : machine.prefetch.bytes = if start % 2 = 0 then [] else [kind.opcode])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (start+kind.offset+(if start % 2 = 0 then 0 else 1)))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageConsHeapTailConsumed kind machine start)
      machine.arch.memory machine.arch.memory := {
  events := fullImageConsHeapTailFetchEvents kind machine start
  bytes := kind.bytes
  decoded := kind.decoded
  actualParse := fullImageCons_heap_tail_decode kind
  exhausted := rfl
  read := fullCompile_cons_heap_tail_read kind compiled code cs found location queue next owner }

end SlispCompiler.Correctness
