import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
import SlispCompiler.Correctness.FullNativeLabel4Branch
import SlispCompiler.Correctness.NativeLabelProvenance

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Exact native Eval guard slice, including speculative bytes, is supplied
by the actual compiler. It is never inferred from runtime label6 bytes. -/
theorem fullCompile_eval_guard_window {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4=.ok target) :
    target+9≤65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))[i]?=some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte) := by
  have targetEq : target=image.entry+13 := by have label:=fullCompile_label4 compiled;rw [found] at label;exact Except.ok.inj label
  have whole := fullCompile_stackGuardTrampolineBytes compiled
  have bytes := congrArg (List.take 9) whole
  simp only [List.take_take] at bytes
  change (image.code.drop 13).take 9=([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) at bytes
  have entryEq := (fullCompile_nativeEntry compiled).1
  have lengthEq := congrArg List.length whole
  simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at lengthEq
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have inside : i<9 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
  have picked := congrArg (fun bs : List Byte => bs[i]?) bytes
  simp only [List.getElem?_take,inside,ite_true,List.getElem?_drop] at picked
  have selectedEq : (([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) : List Byte)[i]? = some byte := selected
  have codeByte : image.code[13+i]?=some byte := by rw [picked];exact selectedEq
  have loaded := code (13+i) byte codeByte
  rw [cs]
  simpa only [targetEq,entryEq,Nat.add_assoc] using loaded

theorem fullCompile_eval_guard_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4=.ok target) :
    target+6≤65536 ∧
      (∀ i byte, ([0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8))[i]?=some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte) := by
  obtain ⟨bound,loaded⟩ := fullCompile_eval_guard_window compiled code cs found
  refine ⟨by omega,?_⟩
  intro i byte selected
  have inside : i<6 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
  apply loaded i byte
  have head : (([0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8)) : List Byte).take 6 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03].map (BitVec.ofNat 8) := by rfl
  rw [← head,List.getElem?_take,if_pos inside] at selected;exact selected

/-- No queue byte is assumed: both instruction alignments are read from
actual RAM words/bytes supplied by the compiler's native-code view. -/
theorem fullCompile_eval_guard_fresh_read {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)) [0x3b,0x26,0xfc,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_eval_guard_code compiled code cs found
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

def fullCompile_eval_guard_fresh_parsed {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 4 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)
  bytes := [0x3b,0x26,0xfc,0xff]
  decoded := fullImageGcGuardDecoded
  actualParse := fullImageGc_guard_decode
  exhausted := rfl
  read := fullCompile_eval_guard_fresh_read compiled code cs found fresh next owner }

end SlispCompiler.Correctness
