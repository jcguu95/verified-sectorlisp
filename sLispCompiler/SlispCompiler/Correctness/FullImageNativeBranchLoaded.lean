import SlispCompiler.Correctness.FullImageNativeBranchQueue
import SlispCompiler.Correctness.FullImageNativeCmpAxLoaded
import SlispCompiler.Correctness.FullNativeDispatchTree

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem NativeDispatchNodePrefixLoaded.equal_event_bytes {image : Image} {machine : Machine} {node site body : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine.arch node site body)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeBranchBytes .equal machine (site+3) := by
  have b3 := loaded 3 (BitVec.ofNat 8 0x74) (by simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes])
  have b4 := loaded 4 (BitVec.ofNat 8 3) (by simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes])
  unfold FullImageNativeBranchBytes
  rw [cs]
  exact ⟨b3.trans (by rfl),by simpa only [Nat.add_assoc] using b4.trans (show (BitVec.ofNat 8 3 : Byte)=3 by rfl)⟩

theorem NativeDispatchNodePrefixLoaded.cmp_next_byte {image : Image} {machine : Machine} {node site body : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine.arch node site body)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+3)))=0x74 := by
  rw [cs]
  exact (loaded 3 (BitVec.ofNat 8 0x74) (by simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes])).trans (by rfl)

theorem NativeDispatchNodePrefixLoaded.equal_next_byte {image : Image} {machine : Machine} {node site body : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine.arch node site body)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 ((site+3)+2)))=0xe9 := by
  rw [cs]
  exact (loaded 5 (BitVec.ofNat 8 0xe9) (by simp [nativeDispatchNodePrefixBytes,nativeDispatchNodeCmpBytes,wordBytes])).trans (by rfl)

theorem NativeDispatchRootBelowRightLoaded.below_event_bytes {image : Image} {machine : Machine} {site left right : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine.arch site left right)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeBranchBytes .below machine (site+11) := by
  have b0 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (site+11)))=BitVec.ofNat 8 0x72 := by
    simpa [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes] using loaded 0 (by decide)
  have b1 : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 ((site+11)+1)))=BitVec.ofNat 8 3 := by
    simpa [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes] using loaded 1 (by decide)
  unfold FullImageNativeBranchBytes
  rw [cs]
  exact ⟨b0.trans (by rfl),b1.trans (by rfl)⟩

theorem NativeDispatchRootBelowRightLoaded.below_next_byte {image : Image} {machine : Machine} {site left right : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine.arch site left right)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment) :
    machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 ((site+11)+2)))=0xe9 := by
  rw [cs]
  have byte : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 ((site+11)+2)))=BitVec.ofNat 8 0xe9 := by
    simpa [nativeDispatchRootBelowRightByte,nativeDispatchRootBelowRightBytes,relativeBytes] using loaded 2 (by decide)
  exact byte.trans (by rfl)

end SlispCompiler.Correctness
