import SlispCompiler.Correctness.FullCompileDataInvariant

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-- Pointwise form of the byte agreement checked by `Full.compileImage` before
    it prepends the pinned runtime atom view to source data. -/
def IndexedByteAgreement (bytes : List Nat) (writes : List (Nat × Byte)) : Prop :=
  ∀ offset byte, (offset,byte) ∈ writes → offset < bytes.length →
    byte = BitVec.ofNat 8 ((bytes[offset]?).getD 0)

theorem indexedByteWrites_member_value {bytes : List Nat} {offset : Nat}
    {byte : Byte} (member : (offset,byte) ∈ indexedByteWrites bytes) :
    ∃ value, bytes[offset]? = some value ∧ byte = BitVec.ofNat 8 value := by
  simp only [indexedByteWrites,List.mem_map] at member
  obtain ⟨pair,pairMember,pairEq⟩ := member
  rcases pair with ⟨value,index⟩
  simp only [Prod.mk.injEq] at pairEq
  rcases pairEq with ⟨rfl,rfl⟩
  rw [List.mem_zipIdx_iff_getElem?] at pairMember
  exact ⟨value,pairMember,rfl⟩

/-- Pointwise agreement is exactly enough to permit intentional overlap with
    the indexed pinned prefix. -/
theorem indexedByteWrites_compatible_of_agreement {bytes : List Nat}
    {writes : List (Nat × Byte)}
    (agreement : IndexedByteAgreement bytes writes) :
    OffsetCompatible (indexedByteWrites bytes) writes := by
  intro first firstMember second secondMember offsetEq
  rcases first with ⟨firstOffset,firstByte⟩
  rcases second with ⟨secondOffset,secondByte⟩
  simp only at offsetEq
  obtain ⟨value,selected,firstValue⟩ :=
    indexedByteWrites_member_value firstMember
  have offsetBound : firstOffset < bytes.length := by
    exact List.getElem?_eq_some_iff.mp selected |>.1
  have agrees := agreement secondOffset secondByte secondMember (by omega)
  have selectedValue :
      BitVec.ofNat 8 ((bytes[firstOffset]?).getD 0) = firstByte := by
    rw [selected]
    simpa using firstValue.symm
  have byteEq : firstByte = secondByte := by
    subst secondOffset
    exact selectedValue.symm.trans agrees.symm
  simp [offsetEq,byteEq]

/-- The checked pointwise agreement plus source uniqueness yields uniqueness
    of the exact pinned-prefix/source-data concatenation. -/
theorem pinnedSource_offsetUnique_of_agreement {sourceData : List (Nat × Byte)}
    (sourceUnique : OffsetUnique sourceData)
    (agreement : IndexedByteAgreement (Binary.bytes.take 471) sourceData) :
    OffsetUnique
      (indexedByteWrites (Binary.bytes.take 471) ++ sourceData) := by
  exact pinnedSource_offsetUnique sourceUnique
    (indexedByteWrites_compatible_of_agreement agreement)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.indexedByteWrites_member_value
#print axioms SlispCompiler.Correctness.indexedByteWrites_compatible_of_agreement
#print axioms SlispCompiler.Correctness.pinnedSource_offsetUnique_of_agreement
