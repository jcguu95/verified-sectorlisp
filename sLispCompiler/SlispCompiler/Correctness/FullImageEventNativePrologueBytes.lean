import SlispCompiler.Correctness.FullImageNativeMoveBxGeneralQueue
import SlispCompiler.Correctness.FullImageNativeMoveAxGeneralQueue
import SlispCompiler.Correctness.FullImageNativeCallContinuation
import SlispCompiler.Correctness.FullImageEventBiosNativeCallFrame
import SlispCompiler.Correctness.FullImageCanonicalEventEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Actual compiler prefix supplies all three instruction-byte contracts.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_event_native_prologue_bound {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : image.entry+9≤65536 := by
  have native := fullCompile_nativeEntry compiled
  have length := congrArg List.length native.2
  simp [Full.nativeEntryBytes,wordBytes] at length
  have bound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  rw [native.1]
  omega

theorem nativeEntry_move_bx_event_bytes {image : Image} {machine : Machine}
    (loaded : NativeEntryBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeMoveBxBytes machine image.entry 2 := by
  refine ⟨?_,?_,?_⟩
  all_goals rw [cs]
  · simpa only [Nat.add_zero] using loaded 0 0xbb (by simp [Full.nativeEntryBytes,wordBytes])
  · have byte := loaded 1 2 (by simp [Full.nativeEntryBytes,wordBytes])
    simpa [BusAccess.lowByte] using byte
  · have byte := loaded 2 0 (by simp [Full.nativeEntryBytes,wordBytes])
    simpa [BusAccess.highByte] using byte

theorem nativeEntry_move_ax_event_bytes {image : Image} {machine : Machine}
    (loaded : NativeEntryBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeMoveAxBytes machine (image.entry+3) (BitVec.ofNat 16 (pointerWord image.sourceRoot)) := by
  refine ⟨?_,?_,?_⟩
  all_goals rw [cs]
  · exact loaded 3 0xb8 (by simp [Full.nativeEntryBytes,wordBytes])
  · rw [fullImageWord_ofNat_lowByte]
    simpa only [Nat.add_assoc] using loaded 4 (BitVec.ofNat 8 (pointerWord image.sourceRoot%256)) (by simp [Full.nativeEntryBytes,wordBytes])
  · rw [fullImageWord_ofNat_highByte]
    simpa only [Nat.add_assoc] using loaded 5 (BitVec.ofNat 8 (pointerWord image.sourceRoot/256%256)) (by simp [Full.nativeEntryBytes,wordBytes])

theorem nativeEntry_call_event_bytes {image : Image} {machine : Machine}
    (loaded : NativeEntryBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeCallBytes machine (image.entry+6) 4 := by
  refine ⟨?_,?_,?_⟩
  all_goals rw [cs]
  · exact loaded 6 0xe8 (by simp [Full.nativeEntryBytes,wordBytes])
  · have byte := loaded 7 4 (by simp [Full.nativeEntryBytes,wordBytes])
    simpa [Nat.add_assoc,BusAccess.lowByte] using byte
  · have byte := loaded 8 0 (by simp [Full.nativeEntryBytes,wordBytes])
    simpa [Nat.add_assoc,BusAccess.highByte] using byte
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_native_prologue_bound
#print axioms SlispCompiler.Correctness.nativeEntry_move_bx_event_bytes
#print axioms SlispCompiler.Correctness.nativeEntry_move_ax_event_bytes
#print axioms SlispCompiler.Correctness.nativeEntry_call_event_bytes
