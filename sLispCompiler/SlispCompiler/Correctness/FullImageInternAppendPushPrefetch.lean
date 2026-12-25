import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
import SlispCompiler.Correctness.FullImageFreshPushAxEventReady
import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Compiler append32 PUSH hands the actual fetched MOV byte to the next
instruction. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_push_prefetch
    (profiles : ExecutionData.Profiles) {text : String} {image : Image}
    {before : InputControl.State Memory} {target : Nat}
    (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target) :
    let middle := fullImageFreshPushAxReturned profiles before
    middle.bus.machine.prefetch.bytes=(if target%2=0 then [0x89] else []) ∧
    middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if target%2=0 then 1 else 0) := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,popWindow,moveWindow,_,_,_,_⟩ := fullCompile_nativeInternAppendCode compiled
  have pushWindow : (image.code.drop (actual-image.layout.codeStart+1)).take 1=[0x89] := by
    simpa [List.take_take] using congrArg (List.take 1) moveWindow
  have same : actual=target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have pushRelative : target-image.layout.codeStart+1=(target+1)-image.layout.codeStart := by omega
  rw [pushRelative] at pushWindow
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+1) [0x89] :=
    NativeSourceLiteralLoaded.of_code (by omega) pushWindow code
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+1)))=0x89 := by
    simpa only [Nat.add_zero,cs] using literal 0 0x89 (by decide)
  have size := congrArg List.length pushWindow
  simp only [List.length_take,List.length_drop,List.length_cons,List.length_nil] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+1<65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 target))=0x89 :=
    (fullImageCode_word_bytes before.bus.machine target fixed bound).2.trans byte
  by_cases even : target%2=0
  · have selected : false=false := rfl
    have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target := cursor
    have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=true
      rw [next,fullImageCode_alignment before.bus.machine target fixed (by omega)]
      simp [even]
    have highRet : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x89 := by
      simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,next,fullImageFreshTripleWord] using high
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_push_ax_returned_frame profiles before
    simp only [even,ite_true]
    refine ⟨?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned,highRet]
    · rw [offset,ip];simp only [fullImageRetFreshConsumed,aligned,ite_true]
      rw [next,entry];simp [BitVec.add_assoc]
  · have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=false
      rw [cursor,fullImageCode_alignment before.bus.machine target fixed (by omega)]
      simp [even]
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_push_ax_returned_frame profiles before
    simp only [even]
    refine ⟨?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned]
    · rw [offset,ip];simp [fullImageRetFreshConsumed,aligned,cursor,entry]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_push_prefetch
