import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
import SlispCompiler.Correctness.FullImageGetTokenFinishBytes
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Current label22 CMP DI,[DS:FFFE], actual four-byte RAM parsing in both alignments.
aided by Muse Spark and Codex. -/
def fullImageRead22BufferCmpDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .alu .cmp .word (.reg .di) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
  formValid := by decide
  length := 4
  remaining := [] }

theorem fullImage_read22_buffer_cmp_decode :
    decode [0x3b,0x3e,0xfe,0xff] = .ok fullImageRead22BufferCmpDecoded := rfl

theorem fullCompile_read22_buffer_cmp_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22=.ok target) :
    target+12≤65536 ∧ (∀ i byte, ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0].map (BitVec.ofNat 8))[i]?=some byte →
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte) := by
  obtain ⟨actual,error,actualFound,_,base,whole,_⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have length := congrArg List.length whole
  simp only [List.length_take,List.length_drop,List.length_map] at length
  have literalLength : ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9]++relativeBytes error (target+12)).length=12 := by simp [relativeBytes,wordBytes]
  rw [literalLength] at length
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have literal : NativeSourceLiteralLoaded image machine.arch target [0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0] :=
    NativeSourceLiteralLoaded.of_code base (by simpa [List.take_take,List.map_append,relativeBytes,wordBytes] using congrArg (List.take 9) whole) code
  refine ⟨by omega,?_⟩
  intro i byte selected
  rw [cs]
  exact literal i byte selected

theorem fullCompile_read22_buffer_cmp_fresh_read {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)) [0x3b,0x3e,0xfe,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_read22_buffer_cmp_code compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have byte (i : Nat) (inside : i < 9) :
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
        (BitVec.ofNat 16 (target+i))) =
        ([0x3b,0x3e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i] :=
    loaded i _ (List.getElem?_eq_getElem inside)
  have pair0 := fullImageCode_word_bytes machine target fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (target+1) fixed (by omega)
  have pair2 := fullImageCode_word_bytes machine (target+2) fixed (by omega)
  have pair3 := fullImageCode_word_bytes machine (target+3) fixed (by omega)
  have low0 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x3b := by
    simpa [Nat.add_zero] using pair0.1.trans (byte 0 (by decide))
  have high0 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x3e :=
    pair0.2.trans (byte 1 (by decide))
  have low1 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0x3e :=
    pair1.1.trans (byte 1 (by decide))
  have high1 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0xfe := by
    simpa [Nat.add_assoc] using pair1.2.trans (byte 2 (by decide))
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+2))) = 0xfe :=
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

def fullCompile_read22_buffer_cmp_fresh_parsed {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)
  bytes := [0x3b,0x3e,0xfe,0xff]
  decoded := fullImageRead22BufferCmpDecoded
  actualParse := fullImage_read22_buffer_cmp_decode
  exhausted := rfl
  read := fullCompile_read22_buffer_cmp_fresh_read compiled code cs found fresh next owner }

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_buffer_cmp_decode
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_cmp_fresh_read
