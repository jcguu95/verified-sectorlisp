import SlispCompiler.Correctness.FullImageGcGuardTailContinuation
import SlispCompiler.Correctness.FullImageGcRelocationRoutes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- All eleven relocation bytes and both destinations are owned by successful
assembly. Actual memory membership and the offset bound are retained. -/
theorem fullCompile_gc_route_code {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    ∃ oldTarget freshTarget,
      lookupLabel image.labels (Full.rawLabel 249) = .ok oldTarget ∧
      lookupLabel image.labels (Full.rawLabel 308) = .ok freshTarget ∧ target+25 ≤ 65536 ∧
      (∀ i byte, ((nativeGcRouteBytes target oldTarget freshTarget).map (BitVec.ofNat 8))[i]? = some byte →
        machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+14+i))) = byte) := by
  obtain ⟨selected,oldTarget,freshTarget,selectedFound,oldFound,freshFound,baseBound,bytes⟩ := fullCompile_nativeGcRelocationCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have size := congrArg List.length bytes
  simp only [List.length_take,List.length_drop,List.length_map] at size
  simp [nativeGcRouteBytes,relativeBytes,wordBytes] at size
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  refine ⟨oldTarget,freshTarget,oldFound,freshFound,by omega,?_⟩
  intro i byte selected
  have bound : i < 11 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa [nativeGcRouteBytes,relativeBytes,wordBytes] using inside
  have same := congrArg (fun bytes : List Byte => bytes[i]?) bytes
  simp only [List.getElem?_take,bound,if_pos,List.getElem?_drop,selected] at same
  have loaded := code ((target-image.layout.codeStart)+14+i) byte same
  have address : image.layout.codeStart+((target-image.layout.codeStart)+14+i) = target+14+i := by omega
  rw [cs]
  simpa only [address] using loaded

theorem fullCompile_gc_di_branch_words {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+14)) = 0x0372 ∧
    fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+15)) = 0xe903 := by
  obtain ⟨oldTarget,freshTarget,oldFound,freshFound,bound,loaded⟩ := fullCompile_gc_route_code compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair14 := fullImageCode_word_bytes machine (target+14) fixed (by omega)
  have pair15 := fullImageCode_word_bytes machine (target+15) fixed (by omega)
  have b0 := loaded 0 (0x72 : Byte) (by rfl)
  have b1 := loaded 1 (0x03 : Byte) (by rfl)
  have b2 := loaded 2 (0xe9 : Byte) (by rfl)
  simp only [Nat.add_zero,Nat.add_assoc,show 14+1=15 by rfl,show 14+2=16 by rfl] at b0 b1 b2
  have low14 := pair14.1.trans b0
  have high14 := pair14.2.trans b1
  have low15 := pair15.1.trans b1
  have high15 := pair15.2.trans (by simpa only [Nat.add_assoc,show 15+1=16 by rfl] using b2)
  have w14 := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+14)))
  have w15 := fullImageWord_bytes_reconstruct (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+15)))
  rw [low14,high14] at w14
  rw [low15,high15] at w15
  exact ⟨w14.symm,w15.symm⟩

/-- Only the data-independent branch controller is shared with stack guard.
Actual parsing below uses native relocation bytes at label7+14, never a
fictional label lookup at label7+10. -/
def fullImageGcDiBranchReturned (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  fullImageGcGuardTailReturned .branch profiles (target+10) before

theorem fullCompile_gc_di_branch_read {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [0x72])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 14 else 15)))
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardTailFetchEvents .branch machine (target+10)) [0x72,0x03]
      (fullImageGcGuardTailConsumed .branch machine (target+10)) machine.arch.memory := by
  obtain ⟨oldTarget,freshTarget,oldFound,freshFound,bound,loaded⟩ := fullCompile_gc_route_code compiled code cs found
  obtain ⟨word14,word15⟩ := fullCompile_gc_di_branch_words compiled code cs found
  have fixed : machine.arch.segments .cs = 0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have parityEq : (target+10) % 2 = target % 2 := by omega
  by_cases even : target % 2 = 0
  · simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,parityEq,even,ite_true]
    have aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+14)) = true := by
      rw [fullImageCode_alignment machine (target+14) fixed (by omega)]; simp [Nat.add_mod,even]
    have read := fullImage_fresh_two_read true machine (BitVec.ofNat 16 (target+14))
      (by simpa [even] using queue) (by simpa [even] using next) owner aligned
    simpa only [Nat.add_assoc,show 10+4=14 by rfl,word14,
      show BusAccess.lowByte (0x0372 : Word) = (0x72 : Byte) by rfl,
      show BusAccess.highByte (0x0372 : Word) = (0x03 : Byte) by rfl] using read
  · simp only [fullImageGcGuardTailFetchEvents,fullImageGcGuardTailConsumed,parityEq,even,ite_false]
    have parity : target % 2 = 1 := by omega
    have aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (target+15)) = true := by
      rw [fullImageCode_alignment machine (target+15) fixed (by omega)]; simp [Nat.add_mod,parity]
    have read := fullImageGc_queued_pair (machine := machine) (first := (0x72 : Byte)) (word := (0xe903 : Word))
      (by simpa [even] using queue) (by simpa [even] using next) owner aligned word15
    simpa only [Nat.add_assoc,show 10+5=15 by rfl,show BusAccess.lowByte (0xe903 : Word) = (0x03 : Byte) by rfl] using read

def fullCompile_gc_di_branch_parsed {text : String} {image : Image} {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (queue : machine.prefetch.bytes = if target % 2 = 0 then [] else [0x72])
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 14 else 15)))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcGuardTailConsumed .branch machine (target+10))
      machine.arch.memory machine.arch.memory := {
  events := fullImageGcGuardTailFetchEvents .branch machine (target+10)
  bytes := [0x72,0x03]
  decoded := FullImageGcGuardTailKind.decoded .branch
  actualParse := fullImageGc_guard_tail_decode .branch
  exhausted := rfl
  read := fullCompile_gc_di_branch_read compiled code cs found queue next owner }

end SlispCompiler.Correctness
