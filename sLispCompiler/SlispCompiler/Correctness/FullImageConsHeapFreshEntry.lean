import SlispCompiler.Correctness.FullImageGcGuardFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsHeapCmpDecoded : Decoded := {
  rawPrefixes := [], prefixAssessment := assessPrefixes []
  instruction := .alu .cmp .word (.reg .cx) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
  formValid := by decide, length := 4, remaining := [] }

theorem fullImageCons_heap_cmp_decode :
    decode [0x3b,0x0e,0xfe,0xff] = .ok fullImageConsHeapCmpDecoded := rfl

/-- Heap CMP and the speculative following JA byte come from native label6. -/
theorem fullCompile_cons_heap_code {text : String} {image : Image}
    {machine : Machine} {target start : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12) :
    start+6 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x0e,0xfe,0xff,0x77,0x03].map (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (start+i))) = byte) := by
  obtain ⟨chosen,overflow,chosenFound,overflowFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapBranchCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  have six := congrArg (List.take 6) bytes
  simp only [List.take_take] at six
  change (image.code.drop ((target-image.layout.codeStart)+12)).take 6 =
    [BitVec.ofNat 8 0x3b,BitVec.ofNat 8 0x0e,BitVec.ofNat 8 0xfe,BitVec.ofNat 8 0xff,
     BitVec.ofNat 8 0x77,BitVec.ofNat 8 0x03] at six
  have size := congrArg List.length six
  simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have bound : i < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1;simpa using inside
  simp only [List.map_cons,List.map_nil] at selected
  have same := congrArg (fun bytes : List Byte => bytes[i]?) six
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have loaded := code ((target-image.layout.codeStart)+12+i) byte same
  have address : image.layout.codeStart+((target-image.layout.codeStart)+12+i) = start+i := by omega
  rw [cs];simpa only [address] using loaded

/-- No queue byte is assumed: both instruction alignments are read from
actual RAM words/bytes supplied by the compiler's native-code view. -/
theorem fullCompile_cons_heap_fresh_read {text : String} {image : Image}
    {machine : Machine} {target start : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 start)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 start)) [0x3b,0x0e,0xfe,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 start)) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_cons_heap_code compiled code cs found location
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have byte (i : Nat) (inside : i < 6) :
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
        (BitVec.ofNat 16 (start+i))) =
        ([0x3b,0x0e,0xfe,0xff,0x77,0x03].map (BitVec.ofNat 8))[i] :=
    loaded i _ (List.getElem?_eq_getElem inside)
  have pair0 := fullImageCode_word_bytes machine start fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (start+1) fixed (by omega)
  have pair2 := fullImageCode_word_bytes machine (start+2) fixed (by omega)
  have pair3 := fullImageCode_word_bytes machine (start+3) fixed (by omega)
  have low0 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 start)) = 0x3b := by
    simpa [Nat.add_zero] using pair0.1.trans (byte 0 (by decide))
  have high0 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 start)) = 0x0e :=
    pair0.2.trans (byte 1 (by decide))
  have low1 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+1))) = 0x0e :=
    pair1.1.trans (byte 1 (by decide))
  have high1 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+1))) = 0xfe := by
    simpa [Nat.add_assoc] using pair1.2.trans (byte 2 (by decide))
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+2))) = 0xfe :=
    pair2.1.trans (byte 2 (by decide))
  have high2 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+2))) = 0xff := by
    simpa [Nat.add_assoc] using pair2.2.trans (byte 3 (by decide))
  have low3 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (start+3))) = 0xff :=
    pair3.1.trans (byte 3 (by decide))
  have cur1 : (BitVec.ofNat 16 start : Word)+1 = BitVec.ofNat 16 (start+1) := BitVec.ofNat_add_ofNat start 1
  have cur2 : (BitVec.ofNat 16 start : Word)+2 = BitVec.ofNat 16 (start+2) := BitVec.ofNat_add_ofNat start 2
  have cur3 : (BitVec.ofNat 16 start : Word)+1+2 = BitVec.ofNat 16 (start+3) := by
    rw [cur1]
    exact (BitVec.ofNat_add_ofNat (start+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  have cur12 : (BitVec.ofNat 16 (start+1) : Word)+2 = BitVec.ofNat 16 (start+3) :=
    (BitVec.ofNat_add_ofNat (start+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  by_cases aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 start) = true
  · simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,aligned,ite_true]
    have even : start % 2 = 0 := by
      rw [fullImageCode_alignment machine start fixed (by omega)] at aligned
      exact of_decide_eq_true aligned
    have aligned2 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 start : Word)+2) = true := by
      rw [cur2,fullImageCode_alignment machine (start+2) fixed (by omega)]
      simp [Nat.add_mod,even]
    have read := fullImage_fresh_four_even_read machine (BitVec.ofNat 16 start) fresh next owner aligned aligned2
    simpa only [cur2,low0,high0,low2,high2] using read
  · have odd : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 start) = false := Bool.eq_false_iff.mpr aligned
    simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,odd,Bool.false_eq_true,ite_false]
    have parity : start % 2 = 1 := by
      rw [fullImageCode_alignment machine start fixed (by omega)] at odd
      have n := of_decide_eq_false odd
      omega
    have aligned1 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 start : Word)+1) = true := by
      rw [cur1,fullImageCode_alignment machine (start+1) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have aligned3 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 start : Word)+1+2) = true := by
      rw [cur3,fullImageCode_alignment machine (start+3) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have first : fullImageFreshFourOddByte machine (BitVec.ofNat 16 start) = 0x3b := by
      simpa [fullImageFreshFourOddByte] using byte 0 (by decide)
    have read := fullImage_fresh_four_odd_read machine (BitVec.ofNat 16 start) fresh next owner odd aligned1 aligned3
    simpa only [cur3,cur1,cur12,first,low1,high1,low3] using read

def fullCompile_cons_heap_fresh_parsed {text : String} {image : Image}
    {machine : Machine} {target start : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 start)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 start)) machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 start)
  bytes := [0x3b,0x0e,0xfe,0xff]
  decoded := fullImageConsHeapCmpDecoded
  actualParse := fullImageCons_heap_cmp_decode
  exhausted := rfl
  read := fullCompile_cons_heap_fresh_read compiled code cs found location fresh next owner }

end SlispCompiler.Correctness
