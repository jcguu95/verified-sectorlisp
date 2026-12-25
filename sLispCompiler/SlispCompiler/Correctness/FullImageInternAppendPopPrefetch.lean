import SlispCompiler.Correctness.FullImageFreshPopAxEventReady
import SlispCompiler.Correctness.FullImageInternAppendBytes
import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Compiler append POP hands the actual fetched F3 byte to the next
instruction. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_pop_prefetch
    (profiles : ExecutionData.Profiles) {text : String} {image : Image}
    {before : InputControl.State Memory} {target : Nat}
    (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+24)) :
    let middle := fullImageFreshPopAxReturned profiles before
    middle.bus.machine.prefetch.bytes=(if (target+24)%2=0 then [0xf3] else []) ∧
    middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if (target+24)%2=0 then 1 else 0) ∧
    middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xf3 := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,_,_,_,_,popWindow,copyWindow⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have pushRelative : target-image.layout.codeStart+25=(target+25)-image.layout.codeStart := by omega
  rw [pushRelative] at copyWindow
  have pushWindow : (image.code.drop ((target+25)-image.layout.codeStart)).take 1=[0xf3].map (BitVec.ofNat 8) := by
    simpa [List.take_take] using congrArg (fun bytes => bytes.take 1) copyWindow
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+25) [0xf3] :=
    NativeSourceLiteralLoaded.of_code (by omega) pushWindow code
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (target+25)))=0xf3 := by
    simpa only [Nat.add_zero,cs] using literal 0 0xf3 (by decide)
  have size := congrArg List.length pushWindow
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+25<65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+24)))=0xf3 :=
    (fullImageCode_word_bytes before.bus.machine (target+24) fixed bound).2.trans byte
  by_cases even : (target+24)%2=0
  · have selected : false=false := rfl
    have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+24) := cursor
    have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=true
      rw [next,fullImageCode_alignment before.bus.machine (target+24) fixed (by omega)]
      simp [even]
    have highRet : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0xf3 := by
      simpa only [fullImageRetCodeWord,fullImageRetCodeAddress,next,fullImageFreshTripleWord] using high
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_pop_ax_returned_frame profiles before
    simp only [even,ite_true]
    refine ⟨?_,?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned,highRet]
    · rw [offset,ip];simp only [fullImageRetFreshConsumed,aligned,ite_true]
      rw [next,entry];simp [BitVec.add_assoc]
    · rw [memory,segments,ip,entry]
      simpa [BitVec.ofNat_add,BitVec.add_assoc] using byte
  · have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
      change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=false
      rw [cursor,fullImageCode_alignment before.bus.machine (target+24) fixed (by omega)]
      simp [even]
    obtain ⟨bytes,offset,_,_,segments,memory,_,ip⟩ := fullImage_fresh_pop_ax_returned_frame profiles before
    simp only [even]
    refine ⟨?_,?_,?_⟩
    · rw [bytes];simp [fullImageRetFreshConsumed,aligned]
    · rw [offset,ip];simp [fullImageRetFreshConsumed,aligned,cursor,entry]
    · rw [memory,segments,ip,entry];simpa [BitVec.ofNat_add,BitVec.add_assoc] using byte
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_pop_prefetch
