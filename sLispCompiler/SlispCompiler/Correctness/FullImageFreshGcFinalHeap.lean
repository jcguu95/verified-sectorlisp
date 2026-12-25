import SlispCompiler.Correctness.FullImageFreshGcReserveTransport

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 3000000

theorem fullImageGcFinishConsFrame_memory
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).memory =
      (gcFinish2 machine).memory := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,
    fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_memory,nativeCons_heapBranch_memory,
    nativeCons_heapCmp_memory,nativeCons_guardSkip_memory,
    nativeCons_guardBranch_memory,nativeCons_cmp_memory]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

theorem fullImageGcFinishConsFrame_segments
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).segments =
      (gcFinish2 machine).segments := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,
    fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_segments,nativeCons_heapBranch_segments,
    nativeCons_heapCmp_segments,nativeCons_guardSkip_segments,
    nativeCons_guardBranch_segments,nativeCons_cmp_segments]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

theorem fullImageGcFinishConsFrame_registers
    (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).regs =
      (gcFinish2 machine).regs := by
  rw [fullImageGcFinishConsAfterHeapSkip,
    fullImageGcFinishConsAfterHeapBranch,
    fullImageGcFinishConsAfterHeapCmp,
    nativeCons_guardSkip_registers,nativeCons_heapBranch_registers,
    nativeCons_heapCmp_registers,
    fullImageGcFinishConsAfterGuardSkip,
    fullImageGcFinishConsAfterGuardBranch,fullImageGcFinishConsAfterCmp,
    nativeCons_guardSkip_registers,nativeCons_guardBranch_registers,
    nativeCons_cmp_registers]
  simp [fullImageGcFinishConsPatchAfter,RuntimeCore.execute,setIp]

/-- The actual post-cdr CALL writes only a separated stack word, so the
staged heap survives before the native Cons guards. -/
theorem FullImageGcRecursiveOwnedPost.finishCall_staged
    {image : Image} {child afterCdr : State} {h : Heap}
    {mark base next outNext count : Nat} {root : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr h mark base
      next outNext count root)
    (ss : child.segments .ss = 0x7c0)
    (upper : (child.regs .sp).toNat+3 < 32768)
    (entry : afterCdr.ip = BitVec.ofNat 16 320) :
    StagedHeap (gcFinish2 afterCdr) h mark base outNext := by
  have childUpper := upper
  have floor := owned.entryStackFloor
  have spNat : (afterCdr.regs .sp).toNat = (child.regs .sp).toNat+2 := by
    rw [owned.post.sp]
    change ((child.regs .sp).toNat+2)%65536 = (child.regs .sp).toNat+2
    exact Nat.mod_eq_of_lt (by omega)
  have layout : FullImageDataStackWordLayout afterCdr (afterCdr.regs .sp) := by
    refine ⟨owned.post.staged.ds,?_,?_,?_⟩
    · rw [owned.post.segments]; exact ss
    · rw [spNat]; omega
    · rw [spNat]; omega
  have stored := fullImageDataStack_stagedHeap_store owned.post.staged layout
    (BitVec.ofNat 16 324)
  apply stagedHeap_frame stored
  · rfl
  · change (gcFinish2 afterCdr).memory = write16 afterCdr.memory
      (physical (afterCdr.segments .ss) (afterCdr.regs .sp)) (BitVec.ofNat 16 324)
    exact gc_finish_call_memory afterCdr entry
  · exact gc_finish_entry_regs afterCdr .cx

/-- Native guard branches preserve the post-CALL heap and frontier; neither
branch is replaced by a successful-history premise. -/
theorem FullImageGcRecursiveOwnedPost.finishGuard_staged
    {image : Image} {child afterCdr : State} {h : Heap}
    {mark base next outNext count target : Nat} {root : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr h mark base
      next outNext count root)
    (ss : child.segments .ss = 0x7c0)
    (upper : (child.regs .sp).toNat+3 < 32768)
    (entry : afterCdr.ip = BitVec.ofNat 16 320) :
    StagedHeap (fullImageGcFinishConsAfterHeapSkip afterCdr target) h mark base outNext := by
  apply stagedHeap_frame (owned.finishCall_staged ss upper entry)
  · exact congrFun (fullImageGcFinishConsFrame_segments afterCdr target) .ds
  · exact fullImageGcFinishConsFrame_memory afterCdr target
  · exact congrFun (fullImageGcFinishConsFrame_registers afterCdr target) .cx

/-- The final scratch allocation and adjustment establish the complete staged
heap of the logical cdr run, extended by the new mapped car/cdr pair. -/
theorem FullImageGcRecursiveOwnedPost.finishAdjusted_staged
    {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext count fuel target : Nat} {carRoot cdr cdrRoot : Ptr}
    (transport : FullImageGcCdrRawTransport image afterCar child src heap mark
      base next carRoot cdr)
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark base
      next outNext count cdrRoot)
    (run : copy src mark fuel heap next cdr =
      some ⟨outHeap,outNext,cdrRoot⟩) :
    StagedHeap (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)))
      (write outHeap outNext (carRoot,cdrRoot)) mark base (outNext+1) := by
  let start := fullImageGcFinishConsAfterHeapSkip afterCdr target
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    owned.post.returned.trans transport.entry.returnAddress
  have stage : StagedHeap start outHeap mark base outNext :=
    owned.finishGuard_staged transport.entry.stackSegment transport.savedCarUpper entry
  have regs : start.regs = (gcFinish2 afterCdr).regs :=
    fullImageGcFinishConsFrame_registers afterCdr target
  have bx : start.regs .bx = 2 := by
    rw [regs,gc_finish_entry_regs]
    exact (owned.post.registers .bx (by decide) (by decide) (by decide) (by decide)).trans
      transport.bx
  have layout := FullImageConsDataLayout.ofStaged stage bx owned.heapRoom
  have region := C.copy_region_invariant run
    (stagedHeap_regionClosed transport.entry.staged
      (source_closed_of_agreement transport.entry.staged.order transport.closed transport.agree))
    transport.entry.staged.order transport.entry.staged.lower
  have rootBound : PtrInHeap outNext cdrRoot :=
    copy_root_ptrInHeap transport.entry.staged.lower transport.entry.rootBound run
  have car : start.regs .di = encodeGcPtr mark base carRoot := by
    rw [regs,gc_finish_entry_regs]
    rw [owned.post.sp]
    exact (owned.post.callerWord transport.entry.stackSegment
      (offset := child.regs .sp+BitVec.ofNat 16 2)
      (by
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        have upper := transport.savedCarUpper
        omega)
      (by
        simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
        have upper := transport.savedCarUpper
        omega)).trans transport.savedCarWord
  have tail : start.regs .ax = encodeGcPtr mark base cdrRoot := by
    rw [regs,gc_finish_entry_regs]
    exact owned.post.rootWord
  have consStage := fullImageCons_stagedHeap stage layout owned.heapRoom car tail
    (ptrInHeap_mono region.1 transport.savedCarBound) rootBound
    (C.allowed_mono region.1 transport.savedCarAllowed) region.2.2
  exact stagedHeap_frame consStage (congrFun (gc_adjust_segments _) .ds)
    (gc_adjust_memory _) (gc_adjust_regs _ .cx)

#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.finishCall_staged
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.finishGuard_staged
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.finishAdjusted_staged
end SlispCompiler.Correctness
