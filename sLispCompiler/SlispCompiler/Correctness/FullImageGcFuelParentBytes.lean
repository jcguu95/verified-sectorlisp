import SlispCompiler.Correctness.FullImageFreshGcParentBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The parent's full two-interval byte frame follows from the two strict
recursive posts and the exact native-prefix/finish store footprints. -/
theorem FullImageGcRecursivePost.freshParent_fuel_outside
    {image : Image} {st child afterCar afterCdr : State} {carHeap cdrHeap : Heap}
    {src heap : Heap} {mark base next carNext cdrNext carCount cdrCount target fuel : Nat}
    {carRoot cdrRoot cdr : Ptr}
    (prefixFrame : FullImageGcFreshPrefixFrame st child)
    (ss : st.segments .ss=0x7c0)
    (lower : 16420 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768)
    (carPost : FullImageGcRecursivePost image child afterCar carHeap mark base
      next carNext carCount carRoot)
    (transport : FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar)
      src heap mark base carNext carRoot cdr)
    (cdrOwned : FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) afterCdr
      cdrHeap mark base carNext cdrNext cdrCount cdrRoot)
    (carFuelFrame : ∀ p : Address, GcOutside child next carNext fuel p → afterCar.memory p = child.memory p)
    (cdrFuelFrame : ∀ p : Address, GcOutside (gcCdr3 afterCar) carNext cdrNext fuel p → afterCdr.memory p = (gcCdr3 afterCar).memory p) :
    ∀ p : Address, GcOutside st next (cdrNext+1)
      (fuel+1) p →
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).memory p =
        st.memory p := by
  have cdrPost := cdrOwned.post
  have childSp : (child.regs .sp).toNat=(st.regs .sp).toNat-4 := by
    rw [prefixFrame.sp]
    exact word_decrement_toNat _ 4 (by omega)
  have carSp : (afterCar.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [carPost.sp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    rw [childSp]; omega
  have cdrSp : ((gcCdr3 afterCar).regs .sp).toNat=(st.regs .sp).toNat-4 := by
    rw [gc_cdr_regs]
    exact (word_decrement_toNat _ 2 (by omega)).trans (by rw [carSp]; omega)
  have finishSp : (afterCdr.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [cdrPost.sp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    rw [cdrSp]; omega
  have carSs : afterCar.segments .ss=0x7c0 := by
    rw [carPost.segments,prefixFrame.segments]; exact ss
  have finishSs : afterCdr.segments .ss=0x7c0 := by
    rw [cdrPost.segments,gc_cdr_segments]; exact carSs
  have finishBx : afterCdr.regs .bx=2 := by
    rw [cdrPost.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact transport.bx
  have finishEntry : afterCdr.ip=320 :=
    cdrPost.returned.trans transport.entry.returnAddress
  have cx : (afterCdr.regs .cx).toNat=32768+4*cdrNext := by
    rw [cdrPost.staged.frontier,encodeCell_toNat cdrPost.staged.capacity]
  have nextLower := carPost.nextLower
  have cdrLower := cdrPost.nextLower
  intro p outside
  have prefixOutside : p.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ p.toNat := by
    unfold GcOutside at outside
    rcases outside with low | middle | high <;> omega
  have carOutside : GcOutside child next carNext fuel p := by
    unfold GcOutside at outside ⊢
    rw [childSp]
    rcases outside with low | middle | high
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,middle.2⟩)
    · exact Or.inr (Or.inr (by omega))
  have cdrPrefixOutside : p.toNat < 31744+((afterCar.regs .sp).toNat-2) ∨
      31744+(afterCar.regs .sp).toNat+2 ≤ p.toNat := by
    rw [carSp]
    rcases prefixOutside with low | high
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have cdrOutside : GcOutside (gcCdr3 afterCar) carNext cdrNext fuel p := by
    unfold GcOutside at outside ⊢
    rw [cdrSp]
    rcases outside with low | middle | high
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inr (by omega))
  have finishStack : p.toNat < 31744+(afterCdr.regs .sp).toNat ∨
      31744+(afterCdr.regs .sp).toNat+2 ≤ p.toNat := by
    rw [finishSp]
    rcases prefixOutside with low | high
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have finishHeap : p.toNat < 31744+(afterCdr.regs .cx).toNat ∨
      31744+(afterCdr.regs .cx).toNat+4 ≤ p.toNat := by
    rw [cx]
    unfold GcOutside at outside
    rcases outside with low | middle | high
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact (fullImageGcFinishAdjusted_interval_frame finishEntry finishSs
    cdrPost.staged.ds finishBx (by rw [cx]; have := cdrOwned.heapRoom; omega)
    finishStack finishHeap).trans
    ((cdrFuelFrame p cdrOutside).trans
      ((fullImageGcCdr_stack_frame transport.entryIp carSs (by rw [carSp]; omega)
        cdrPrefixOutside).trans
        ((carFuelFrame p carOutside).trans
          (prefixFrame.stack_frame ss (by omega) prefixOutside))))

#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.freshParent_fuel_outside
end SlispCompiler.Correctness
