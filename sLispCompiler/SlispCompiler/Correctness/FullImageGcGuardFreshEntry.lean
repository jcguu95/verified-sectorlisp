import SlispCompiler.Correctness.FullImageFreshFourRead
import SlispCompiler.Correctness.FullImageGcGuardPrecondition

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcGuardDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .alu .cmp .word (.reg .sp) (.operand (.mem ⟨.direct,0xfffc,.word⟩))
  formValid := by decide
  length := 4
  remaining := [] }

theorem fullImageGc_guard_decode :
    decode [0x3b,0x26,0xfc,0xff] = .ok fullImageGcGuardDecoded := rfl

/-- Successful assembly supplies all guard bytes and the no-wrap bound. -/
theorem fullCompile_gc_guard_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    target+9 ≤ 65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map
        (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (target+i))) = byte) := by
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeGcStackGuardCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have size := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have bound : i < 9 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) bytes
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have loaded := code ((target-image.layout.codeStart)+i) byte same
  have address : image.layout.codeStart+((target-image.layout.codeStart)+i) = target+i := by omega
  rw [cs]
  simpa only [address] using loaded

theorem fullImageCode_next {offset : Nat} (bound : offset+1 < 65536) :
    SectorLisp.X86.physical (0x2000 : Word) (BitVec.ofNat 16 offset)+1 =
      SectorLisp.X86.physical (0x2000 : Word) (BitVec.ofNat 16 (offset+1)) := by
  change SectorLisp.X86.physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset)+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 (offset+1))
  rw [fullCode_physical (by omega),fullCode_physical bound]
  exact BitVec.ofNat_add_ofNat _ 1

theorem fullImageCode_word_bytes (machine : Machine) (offset : Nat)
    (cs : machine.arch.segments .cs = 0x2000) (bound : offset+1 < 65536) :
    BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 offset)) =
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 offset)) ∧
    BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 offset)) =
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (offset+1))) := by
  refine ⟨fullImageRam_read16_lowByte _ _,?_⟩
  rw [fullImageFreshTripleWord,fullImageRam_read16_highByte,cs,fullImageCode_next bound]

 def fullImageGcGuardCodeAligned (machine : Machine) (cursor : Word) : Bool :=
  (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) cursor)).aligned

def fullImageGcGuardConsumed (machine : Machine) (cursor : Word) : Machine :=
  if fullImageGcGuardCodeAligned machine cursor then fullImageFreshFourEvenConsumed machine cursor
  else fullImageFreshFourOddConsumed machine cursor

def fullImageGcGuardFetchEvents (machine : Machine) (cursor : Word) : List PrefetchBus.Event :=
  if fullImageGcGuardCodeAligned machine cursor then fullImageFreshFourEvenEvents machine cursor
  else fullImageFreshFourOddEvents machine cursor


theorem fullImageCode_alignment (machine : Machine) (offset : Nat)
    (cs : machine.arch.segments .cs = 0x2000) (bound : offset < 65536) :
    fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 offset) = decide (offset % 2 = 0) := by
  unfold fullImageGcGuardCodeAligned
  rw [cs]
  change (BusAccess.Target.memory (SectorLisp.X86.physical
    (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset))).aligned = _
  rw [fullCode_physical bound]
  have range : 16*0x2000+offset < 1048576 := by omega
  simp [BusAccess.Target.aligned,BitVec.toNat_ofNat,Nat.mod_eq_of_lt range,Nat.add_mod]

/-- No queue byte is assumed: both instruction alignments are read from
actual RAM words/bytes supplied by the compiler's native-code view. -/
theorem fullCompile_gc_guard_fresh_read {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)) [0x3b,0x26,0xfc,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_gc_guard_code compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have byte (i : Nat) (inside : i < 9) :
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
        (BitVec.ofNat 16 (target+i))) =
        ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i] :=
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
      simp [Nat.add_mod,even]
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

def fullCompile_gc_guard_fresh_parsed {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)
  bytes := [0x3b,0x26,0xfc,0xff]
  decoded := fullImageGcGuardDecoded
  actualParse := fullImageGc_guard_decode
  exhausted := rfl
  read := fullCompile_gc_guard_fresh_read compiled code cs found fresh next owner }

end SlispCompiler.Correctness
