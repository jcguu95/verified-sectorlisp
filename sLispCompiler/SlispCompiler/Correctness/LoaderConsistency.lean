import SlispCompiler.Correctness.FullLoaderInvariant
import SlispCompiler.Correctness.RuntimePatchBounds

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-- A write list is functional when every two writes to one offset agree. -/
def WritesConsistent (writes : List (Nat × Byte)) : Prop :=
  ∀ offset first second,
    (offset,first) ∈ writes → (offset,second) ∈ writes → first = second

theorem writesConsistent_append {left right : List (Nat × Byte)}
    (leftConsistent : WritesConsistent left)
    (rightConsistent : WritesConsistent right)
    (separate : ∀ leftOffset leftByte rightOffset rightByte,
      (leftOffset,leftByte) ∈ left → (rightOffset,rightByte) ∈ right →
      leftOffset ≠ rightOffset) :
    WritesConsistent (left ++ right) := by
  intro offset first second firstMember secondMember
  simp only [List.mem_append] at firstMember secondMember
  rcases firstMember with firstLeft | firstRight <;>
    rcases secondMember with secondLeft | secondRight
  · exact leftConsistent offset first second firstLeft secondLeft
  · exact False.elim
      (separate offset first offset second firstLeft secondRight rfl)
  · exact False.elim
      (separate offset second offset first secondLeft firstRight rfl)
  · exact rightConsistent offset first second firstRight secondRight

/-- Adding a common physical base preserves write consistency. -/
theorem writesConsistent_map_add {writes : List (Nat × Byte)}
    (consistent : WritesConsistent writes) (base : Nat) :
    WritesConsistent
      (writes.map (fun (offset,byte) => (base+offset,byte))) := by
  intro address first second firstMember secondMember
  rcases List.mem_map.1 firstMember with ⟨firstWrite,firstSource,firstEq⟩
  rcases List.mem_map.1 secondMember with ⟨secondWrite,secondSource,secondEq⟩
  rcases firstWrite with ⟨firstOffset,firstValue⟩
  rcases secondWrite with ⟨secondOffset,secondValue⟩
  simp only at firstEq secondEq
  injection firstEq with firstAddress firstByte
  injection secondEq with secondAddress secondByte
  have offsetEq : firstOffset = secondOffset := by omega
  subst secondOffset
  have valueEq := consistent firstOffset firstValue secondValue
    firstSource secondSource
  exact firstByte.symm.trans (valueEq.trans secondByte)

/-- `zipIdx` gives the native code bytes one unique offset each. -/
theorem codeOffsetWrites_consistent (code : List Byte) (codeStart : Nat) :
    WritesConsistent
      (code.zipIdx.map (fun (byte,index) => (codeStart+index,byte))) := by
  intro offset first second firstMember secondMember
  rcases List.mem_map.1 firstMember with ⟨firstPair,firstZipped,firstEq⟩
  rcases List.mem_map.1 secondMember with ⟨secondPair,secondZipped,secondEq⟩
  rcases firstPair with ⟨firstValue,firstIndex⟩
  rcases secondPair with ⟨secondValue,secondIndex⟩
  simp only at firstEq secondEq
  injection firstEq with firstOffset firstByte
  injection secondEq with secondOffset secondByte
  have indexEq : firstIndex = secondIndex := by omega
  subst secondIndex
  have valueEq := zipIdx_value_unique firstZipped secondZipped
  exact firstByte.symm.trans (valueEq.trans secondByte)

/-- The compiler-facing facts needed to show that all three loader write
    classes are mutually compatible.  `dataConsistent` is the only field that
    depends on source-symbol and source-heap construction. -/
structure FullLoaderWriteFacts (image : Image) : Prop where
  addresses : FullLoaderAddressFacts image
  dataConsistent : WritesConsistent image.dataBytes
  runtimeConsistent : WritesConsistent image.runtimeCode
  codeStart : 471 ≤ image.layout.codeStart
  runtimeBeforeCode : ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    offset < 471

/-- Fixed full-image segments, bounded offsets and functional component lists
    imply that the executable loader never receives two disagreeing writes to
    one physical address. -/
theorem loadImageWritesConsistent_of_fullFacts {image : Image}
    (facts : FullLoaderWriteFacts image) : LoadImageWritesConsistent image := by
  let codeOffsets := image.code.zipIdx.map (fun (byte,index) =>
    (image.layout.codeStart+index,byte))
  have dataPhysical : WritesConsistent
      (image.dataBytes.map (fun (offset,byte) =>
        (16*image.layout.segment+offset,byte))) :=
    writesConsistent_map_add facts.dataConsistent _
  have runtimePhysical : WritesConsistent
      (image.runtimeCode.map (fun (offset,byte) =>
        (16*image.executionSegment+offset,byte))) :=
    writesConsistent_map_add facts.runtimeConsistent _
  have codePhysical : WritesConsistent
      (codeOffsets.map (fun (offset,byte) =>
        (16*image.executionSegment+offset,byte))) :=
    writesConsistent_map_add
      (codeOffsetWrites_consistent image.code image.layout.codeStart) _
  have runtimeCodeSeparate : ∀ runtimeOffset runtimeByte codeOffset codeByte,
      (runtimeOffset,runtimeByte) ∈
        image.runtimeCode.map (fun (offset,byte) =>
          (16*image.executionSegment+offset,byte)) →
      (codeOffset,codeByte) ∈
        codeOffsets.map (fun (offset,byte) =>
          (16*image.executionSegment+offset,byte)) →
      runtimeOffset ≠ codeOffset := by
    intro runtimeAddress runtimeByte codeAddress codeByte runtimeMember codeMember
    rcases List.mem_map.1 runtimeMember with
      ⟨⟨runtimeOffset,runtimeValue⟩,runtimeSource,runtimeEq⟩
    rcases List.mem_map.1 codeMember with
      ⟨⟨codeOffset,codeValue⟩,codeSource,codeEq⟩
    rcases List.mem_map.1 codeSource with
      ⟨⟨sourceByte,index⟩,indexSource,indexEq⟩
    simp only at runtimeEq codeEq indexEq
    injection runtimeEq with runtimeAddressEq runtimeByteEq
    injection codeEq with codeAddressEq codeByteEq
    injection indexEq with codeOffsetEq codeValueEq
    intro addressEq
    have runtimeBound := facts.runtimeBeforeCode runtimeOffset runtimeValue runtimeSource
    have codeStartBound := facts.codeStart
    omega
  have codeSide := writesConsistent_append runtimePhysical codePhysical
    runtimeCodeSeparate
  have dataCodeSeparate : ∀ dataOffset dataByte codeOffset codeByte,
      (dataOffset,dataByte) ∈
        image.dataBytes.map (fun (offset,byte) =>
          (16*image.layout.segment+offset,byte)) →
      (codeOffset,codeByte) ∈
        image.runtimeCode.map (fun (offset,byte) =>
          (16*image.executionSegment+offset,byte)) ++
        codeOffsets.map (fun (offset,byte) =>
          (16*image.executionSegment+offset,byte)) →
      dataOffset ≠ codeOffset := by
    intro dataAddress dataByte codeAddress codeByte dataMember codeMember
    rcases List.mem_map.1 dataMember with
      ⟨⟨dataOffset,dataValue⟩,dataSource,dataEq⟩
    simp only [List.mem_append] at codeMember
    rcases codeMember with runtimeMember | nativeMember
    · rcases List.mem_map.1 runtimeMember with
        ⟨⟨codeOffset,codeValue⟩,codeSource,codeEq⟩
      simp only at dataEq codeEq
      injection dataEq with dataAddressEq dataByteEq
      injection codeEq with codeAddressEq codeByteEq
      have dataBound := facts.addresses.dataOffsets dataOffset dataValue dataSource
      rw [facts.addresses.dataSegment] at dataAddressEq
      rw [facts.addresses.executionSegment] at codeAddressEq
      intro addressEq
      omega
    · rcases List.mem_map.1 nativeMember with
        ⟨⟨codeOffset,codeValue⟩,codeSource,codeEq⟩
      simp only at dataEq codeEq
      injection dataEq with dataAddressEq dataByteEq
      injection codeEq with codeAddressEq codeByteEq
      have dataBound := facts.addresses.dataOffsets dataOffset dataValue dataSource
      rw [facts.addresses.dataSegment] at dataAddressEq
      rw [facts.addresses.executionSegment] at codeAddressEq
      intro addressEq
      omega
  unfold LoadImageWritesConsistent loadImageWrites
  change WritesConsistent
    (image.dataBytes.map (fun (offset,byte) =>
      (16*image.layout.segment+offset,byte)) ++
    (image.runtimeCode ++ codeOffsets).map (fun (offset,byte) =>
      (16*image.executionSegment+offset,byte)))
  rw [List.map_append]
  exact writesConsistent_append dataPhysical codeSide dataCodeSeparate

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.loadImageWritesConsistent_of_fullFacts
