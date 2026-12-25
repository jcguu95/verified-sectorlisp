import SlispCompiler.Correctness.FullImageFreshOddPairRead
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageGcDiEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcDiCmpDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .alu .cmp .word (.reg .di) (.operand (.reg .dx))
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImageGc_di_cmp_decode : decode [0x39,0xd7] = .ok fullImageGcDiCmpDecoded := rfl

theorem fullCompile_gc_di_code {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    target+16 ≤ 65536 ∧
      (∀ i byte, ([0x39,0xd7,0x72,0x03].map (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
          (BitVec.ofNat 16 (target+12+i))) = byte) := by
  obtain ⟨selected,oldTarget,selectedFound,oldFound,baseBound,bytes⟩ := fullCompile_nativeGcDiCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have size := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨by omega,?_⟩
  intro i byte selected
  have bound : i < 4 := by have inside := (List.getElem?_eq_some_iff.mp selected).1; simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) bytes
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have loaded := code ((target-image.layout.codeStart)+12+i) byte same
  have address : image.layout.codeStart+((target-image.layout.codeStart)+12+i) = target+12+i := by omega
  rw [cs]
  simpa only [address] using loaded

def fullImageGcDiCmpConsumed (machine : Machine) (target : Nat) : Machine :=
  if target % 2 = 0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 (target+12))
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 (target+12))

def fullImageGcDiCmpFetchEvents (machine : Machine) (target : Nat) : List PrefetchBus.Event :=
  if target % 2 = 0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 (target+12))
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 (target+12))

theorem fullCompile_gc_di_cmp_words {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+12)) = 0xd739 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+13)) = 0x72d7 := by
  obtain ⟨bound,loaded⟩ := fullCompile_gc_di_code compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair12 := fullImageCode_word_bytes machine (target+12) fixed (by omega)
  have pair13 := fullImageCode_word_bytes machine (target+13) fixed (by omega)
  have b0 := loaded 0 (0x39 : Byte) (by decide)
  have b1 := loaded 1 (0xd7 : Byte) (by decide)
  have b2 := loaded 2 (0x72 : Byte) (by decide)
  simp only [Nat.add_zero,Nat.add_assoc,show 12+1=13 by rfl,show 12+2=14 by rfl] at b0 b1 b2
  have low12 := pair12.1.trans b0
  have high12 := pair12.2.trans b1
  have low13 := pair13.1.trans b1
  have high13 := pair13.2.trans (by simpa only [Nat.add_assoc,show 13+1=14 by rfl] using b2)
  have w12 := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+12)))
  have w13 := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+13)))
  rw [low12,high12] at w12
  rw [low13,high13] at w13
  exact ⟨w12.symm,w13.symm⟩

theorem fullCompile_gc_di_cmp_fresh_read {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcDiCmpFetchEvents machine target) [0x39,0xd7]
      (fullImageGcDiCmpConsumed machine target) machine.arch.memory := by
  obtain ⟨bound,loaded⟩ := fullCompile_gc_di_code compiled code cs found
  obtain ⟨word12,word13⟩ := fullCompile_gc_di_cmp_words compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have cur : (BitVec.ofNat 16 (target+12) : Word)+1 = BitVec.ofNat 16 (target+13) :=
    (BitVec.ofNat_add_ofNat (target+12) 1).trans (congrArg (BitVec.ofNat 16) (by omega))
  by_cases even : target % 2 = 0
  · simp only [fullImageGcDiCmpFetchEvents,fullImageGcDiCmpConsumed,even,ite_true]
    have aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+12)) = true := by
      rw [fullImageCode_alignment machine (target+12) fixed (by omega)]; simp [Nat.add_mod,even]
    have read := fullImage_fresh_two_read true machine (BitVec.ofNat 16 (target+12)) fresh next owner aligned
    simpa only [word12,show BusAccess.lowByte (0xd739 : Word) = (0x39 : Byte) by rfl,
      show BusAccess.highByte (0xd739 : Word) = (0xd7 : Byte) by rfl] using read
  · simp only [fullImageGcDiCmpFetchEvents,fullImageGcDiCmpConsumed,even,ite_false]
    have parity : target % 2 = 1 := by omega
    have odd : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+12)) = false := by
      rw [fullImageCode_alignment machine (target+12) fixed (by omega)]; simp [Nat.add_mod,parity]
    have aligned : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 (target+12) : Word)+1) = true := by
      rw [cur,fullImageCode_alignment machine (target+13) fixed (by omega)]; simp [Nat.add_mod,parity]
    have first : fullImageFreshOddPairByte machine (BitVec.ofNat 16 (target+12)) = 0x39 := by
      simpa only [fullImageFreshOddPairByte,Nat.add_zero] using loaded 0 (0x39 : Byte) (by decide)
    have read := fullImage_fresh_odd_pair_read machine (BitVec.ofNat 16 (target+12)) fresh next owner odd aligned
    simpa only [first,cur,word13,show BusAccess.lowByte (0x72d7 : Word) = (0xd7 : Byte) by rfl] using read

def fullCompile_gc_di_cmp_fresh_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcDiCmpConsumed machine target)
      machine.arch.memory machine.arch.memory := {
  events := fullImageGcDiCmpFetchEvents machine target
  bytes := [0x39,0xd7]
  decoded := fullImageGcDiCmpDecoded
  actualParse := fullImageGc_di_cmp_decode
  exhausted := rfl
  read := fullCompile_gc_di_cmp_fresh_read compiled code cs found fresh next owner }

end SlispCompiler.Correctness
