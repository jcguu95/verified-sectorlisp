import SlispCompiler.Correctness.FullImageRead22NulCacheViewResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- The real two-byte NUL fetch retains XCHG96 only at odd entry.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_nul_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22=.ok target) :
    (fullImageRead22NulReturned false profiles (target+12) before).bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x96]) ∧
    (fullImageRead22NulReturned false profiles (target+12) before).bus.machine.prefetch.nextOffset=
      BitVec.ofNat 16 (target+14+(if target%2=0 then 0 else 1)) := by
  have frame := (fullImage_read22_nul_returned_frame false profiles (target+12) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullCompile_read22_nul_code compiled code cs found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have pair := fullImageCode_word_bytes before.bus.machine (target+13) fixed (by omega)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+13)))=0x96 :=
    pair.2.trans (by simpa only [Nat.add_assoc] using loaded 2 (0x96 : Byte) (by decide))
  have cursor : (BitVec.ofNat 16 (target+12) : Word)+1=BitVec.ofNat 16 (target+13) := by
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 1
  simp only [fullImageRead22NulConsumed,Bool.false_eq_true,ite_false]
  by_cases even : target%2=0
  · simp only [Nat.add_mod,even,show 12%2=0 by decide,Nat.zero_add,ite_true]
    exact ⟨rfl,by
      change (BitVec.ofNat 16 (target+12) : Word)+2=BitVec.ofNat 16 (target+14+0)
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2⟩
  · have odd : (target+12)%2≠0 := by simpa [Nat.add_mod] using even
    simp only [odd,even,ite_false]
    refine ⟨?_,?_⟩
    · simp only [fullImageFreshOddPairConsumed,fullImageGcPairConsumed,cursor,high]
    · change (BitVec.ofNat 16 (target+12) : Word)+1+2=BitVec.ofNat 16 (target+14+1)
      rw [BitVec.add_assoc]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 3
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_nul_returned_queue
