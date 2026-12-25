import SlispCompiler.Correctness.FullImageInternSearchPopPrefetch
import SlispCompiler.Correctness.FullImageNativePushSiExecutionResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Natural queue after the compiler search30 reload. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_search_reload_prefetch
    (profiles : ExecutionData.Profiles) {text : String} {image : Image}
    {before : InputControl.State Memory} {target : Nat}
    (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if target%2=0 then 0 else 1))) :
    let middle := fullImageNativePopSiReturned (decide (target%2≠0)) profiles before
    let final := fullImageNativePushSiReturned (decide (target%2=0)) profiles middle
    final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
    final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
  let middle := fullImageNativePopSiReturned (decide (target%2≠0)) profiles before
  obtain ⟨_,offset,_⟩ := fullCompile_intern_search_pop_prefetch profiles compiled code cs found entry cursor
  have ip : middle.bus.machine.arch.ip=before.bus.machine.arch.ip+1 := by
    by_cases even : target%2=0 <;> simp [middle,even,fullImageNativePopSiReturned] <;> rfl
  have memory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    by_cases even : target%2=0 <;> simp [middle,even,fullImageNativePopSiReturned] <;> rfl
  have segments : middle.bus.machine.arch.segments=before.bus.machine.arch.segments := by
    by_cases even : target%2=0 <;> simp [middle,even,fullImageNativePopSiReturned] <;> rfl
  by_cases even : target%2=0
  · have selected : decide (target%2=0)=true := by simp [even]
    dsimp only [fullImageNativePushSiReturned]
    rw [selected]
    simp only [ite_true]
    obtain ⟨bytes,next,_,_,_,_,_,_⟩ := fullImage_queued_push_si_returned_frame profiles middle
    refine ⟨?_,?_⟩
    · simpa [middle,even,fullImageQueuedPushSiConsumed,Prefetch.consume] using bytes
    · rw [next]
      change middle.bus.machine.prefetch.nextOffset=_
      rw [offset,ip,entry];simp [even,BitVec.ofNat_add,BitVec.add_assoc]
  · have selected : decide (target%2=0)=false := by simp [even]
    have nextOffset : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+1) := by
      rw [offset,ip,entry];simp [even,BitVec.ofNat_add]
    obtain ⟨actual,next,actualFound,_,base,_,_,movWindow,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
    have same : actual=target := by
      rw [found] at actualFound
      exact (Except.ok.inj actualFound).symm
    subst actual
    have relative : target-image.layout.codeStart+2=(target+2)-image.layout.codeStart := by omega
    rw [relative] at movWindow
    have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+2) [0x89,0xe9] :=
      NativeSourceLiteralLoaded.of_code (by omega) movWindow code
    have byte : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+2)))=0x89 := by
      rw [memory,segments,cs]
      simpa only [Nat.add_zero] using literal 0 0x89 (by decide)
    have size := congrArg List.length movWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    have bound : target+2<65536 := by omega
    have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
      rw [segments,cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    have high : BusAccess.highByte (fullImageFreshTripleWord middle.bus.machine (BitVec.ofNat 16 (target+1)))=0x89 :=
      (fullImageCode_word_bytes middle.bus.machine (target+1) fixed (by omega)).2.trans
        (by simpa only [show target+1+1=target+2 by omega] using byte)
    have aligned : (PrefetchBus.target middle.bus.machine).aligned=true := by
      change fullImageGcGuardCodeAligned middle.bus.machine middle.bus.machine.prefetch.nextOffset=true
      rw [nextOffset,fullImageCode_alignment middle.bus.machine (target+1) fixed (by omega)]
      have e : (target+1)%2=0 := by omega
      simp [e]
    have highRet : BusAccess.highByte (fullImageRetCodeWord middle.bus.machine)=0x89 := by
      simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,nextOffset,fullImageFreshTripleWord] using high
    dsimp only [fullImageNativePushSiReturned]
    rw [selected]
    simp only [Bool.false_eq_true,ite_false]
    obtain ⟨bytes,next,_,_,_,_,_,_⟩ := fullImage_fresh_push_si_returned_frame profiles middle
    refine ⟨?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned,highRet,even]
    · rw [next];simp only [fullImageRetFreshConsumed,aligned,ite_true]
      rw [nextOffset];simp [even,BitVec.ofNat_add,BitVec.add_assoc]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_reload_prefetch
