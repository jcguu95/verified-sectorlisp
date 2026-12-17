import SlispCompiler.Correctness.LoaderMemory

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-! Pure list invariants for the data writes assembled by `Full.compileWithSymbols`.
They factor the arithmetic facts away from the monadic compiler loops. -/

/-- No two (not necessarily distinct occurrences of) writes at one offset carry
    different pairs.  In particular, their byte values agree. -/
def OffsetUnique (writes : List (Nat × Byte)) : Prop :=
  ∀ first second, first ∈ writes → second ∈ writes →
    first.1 = second.1 → first = second

def OffsetDisjoint (left right : List (Nat × Byte)) : Prop :=
  ∀ first, first ∈ left → ∀ second, second ∈ right → first.1 ≠ second.1

/-- Cross-list version of `OffsetUnique`, allowing an intentional overlap only
    when both lists carry exactly the same write. -/
def OffsetCompatible (left right : List (Nat × Byte)) : Prop :=
  ∀ first, first ∈ left → ∀ second, second ∈ right →
    first.1 = second.1 → first = second

theorem OffsetUnique.byte_eq {writes : List (Nat × Byte)}
    (unique : OffsetUnique writes) {offset : Nat} {first second : Byte}
    (firstMember : (offset,first) ∈ writes)
    (secondMember : (offset,second) ∈ writes) : first = second := by
  have pairEq := unique (offset,first) (offset,second)
    firstMember secondMember rfl
  exact Prod.mk.inj pairEq |>.2

theorem OffsetUnique.append {left right : List (Nat × Byte)}
    (leftUnique : OffsetUnique left) (rightUnique : OffsetUnique right)
    (disjoint : OffsetDisjoint left right) : OffsetUnique (left ++ right) := by
  intro first second firstMember secondMember offsetEq
  simp only [List.mem_append] at firstMember secondMember
  rcases firstMember with firstLeft|firstRight <;>
    rcases secondMember with secondLeft|secondRight
  · exact leftUnique first second firstLeft secondLeft offsetEq
  · exact False.elim (disjoint first firstLeft second secondRight offsetEq)
  · exact False.elim (disjoint second secondLeft first firstRight offsetEq.symm)
  · exact rightUnique first second firstRight secondRight offsetEq

theorem OffsetUnique.appendCompatible {left right : List (Nat × Byte)}
    (leftUnique : OffsetUnique left) (rightUnique : OffsetUnique right)
    (compatible : OffsetCompatible left right) : OffsetUnique (left ++ right) := by
  intro first second firstMember secondMember offsetEq
  simp only [List.mem_append] at firstMember secondMember
  rcases firstMember with firstLeft|firstRight <;>
    rcases secondMember with secondLeft|secondRight
  · exact leftUnique first second firstLeft secondLeft offsetEq
  · exact compatible first firstLeft second secondRight offsetEq
  · exact (compatible second secondLeft first firstRight offsetEq.symm).symm
  · exact rightUnique first second firstRight secondRight offsetEq

theorem offsetCompatible_of_disjoint {left right : List (Nat × Byte)}
    (disjoint : OffsetDisjoint left right) : OffsetCompatible left right := by
  intro first firstMember second secondMember offsetEq
  exact False.elim (disjoint first firstMember second secondMember offsetEq)

theorem OffsetUnique.reverse {writes : List (Nat × Byte)}
    (unique : OffsetUnique writes) : OffsetUnique writes.reverse := by
  intro first second firstMember secondMember
  rw [List.mem_reverse] at firstMember secondMember
  exact unique first second firstMember secondMember

theorem OffsetUnique.mapOffset {writes : List (Nat × Byte)} {f : Nat → Nat}
    (unique : OffsetUnique writes) (injective : Function.Injective f) :
    OffsetUnique (writes.map fun write => (f write.1,write.2)) := by
  intro first second firstMember secondMember offsetEq
  simp only [List.mem_map] at firstMember secondMember
  obtain ⟨firstSource,firstSourceMember,rfl⟩ := firstMember
  obtain ⟨secondSource,secondSourceMember,rfl⟩ := secondMember
  have sourceOffsetEq : firstSource.1 = secondSource.1 := injective offsetEq
  have sourceEq := unique firstSource secondSource firstSourceMember
    secondSourceMember sourceOffsetEq
  subst secondSource
  rfl

theorem OffsetUnique.addBase {writes : List (Nat × Byte)} (base : Nat)
    (unique : OffsetUnique writes) :
    OffsetUnique (writes.map fun write => (base+write.1,write.2)) := by
  exact unique.mapOffset (fun {_ _} equal => Nat.add_left_cancel equal)

theorem offsetDisjoint_of_ranges {left right : List (Nat × Byte)} {boundary : Nat}
    (leftUpper : ∀ write, write ∈ left → write.1 < boundary)
    (rightLower : ∀ write, write ∈ right → boundary ≤ write.1) :
    OffsetDisjoint left right := by
  intro first firstMember second secondMember equal
  have upper := leftUpper first firstMember
  have lower := rightLower second secondMember
  rw [equal] at upper
  omega

def indexedByteWrites (bytes : List Nat) : List (Nat × Byte) :=
  bytes.zipIdx.map (fun (value,index) => (index,BitVec.ofNat 8 value))

theorem indexedByteWrites_offsetUnique (bytes : List Nat) :
    OffsetUnique (indexedByteWrites bytes) := by
  intro first second firstMember secondMember offsetEq
  simp only [indexedByteWrites,List.mem_map] at firstMember secondMember
  obtain ⟨firstPair,firstPairMember,firstEq⟩ := firstMember
  obtain ⟨secondPair,secondPairMember,secondEq⟩ := secondMember
  rcases firstPair with ⟨firstValue,firstIndex⟩
  rcases secondPair with ⟨secondValue,secondIndex⟩
  have firstOffset : first.1 = firstIndex := by
    simpa using congrArg Prod.fst firstEq.symm
  have secondOffset : second.1 = secondIndex := by
    simpa using congrArg Prod.fst secondEq.symm
  have indexEq : firstIndex = secondIndex := by omega
  have valueEq : firstValue = secondValue := by
    rw [List.mem_zipIdx_iff_getElem?] at firstPairMember secondPairMember
    rw [← indexEq] at secondPairMember
    rw [firstPairMember] at secondPairMember
    exact Option.some.inj secondPairMember
  subst secondValue
  rw [← indexEq] at secondEq
  exact firstEq.symm.trans secondEq

/-- The overlap between the pinned 471-byte atom view and generated symbol
    data is harmless once the compiler's byte-agreement check is exposed. -/
theorem pinnedSource_offsetUnique {sourceData : List (Nat × Byte)}
    (sourceUnique : OffsetUnique sourceData)
    (agrees : OffsetCompatible
      (indexedByteWrites (Binary.bytes.take 471)) sourceData) :
    OffsetUnique
      (indexedByteWrites (Binary.bytes.take 471) ++ sourceData) := by
  exact OffsetUnique.appendCompatible
    (indexedByteWrites_offsetUnique _) sourceUnique agrees

/-- Four bytes emitted for one source heap cell. -/
def fullHeapCellWrites (base index : Nat) (cell : Cell) : List (Nat × Byte) :=
  (wordBytes (pointerWord cell.1) ++ wordBytes (pointerWord cell.2)).zipIdx.map
    (fun (value,j) => (base+4*index+j,BitVec.ofNat 8 value))

/-- Pure normal form of the nested heap-data loops in `compileWithSymbols`. -/
def fullHeapWrites (base : Nat) (heap : Array Cell) : List (Nat × Byte) :=
  (heap.toList.zipIdx.map fun (cell,index) =>
    fullHeapCellWrites base index cell).flatten

/-- The proof-oriented heap-write normal form is definitionally equal to the
    helper used by the production compiler. -/
theorem heapDataBytes_eq_fullHeapWrites (base : Nat) (heap : Array Cell) :
    Full.heapDataBytes base heap = fullHeapWrites base heap := by
  rfl

theorem fullHeapCellWrites_offset {base index offset : Nat} {cell : Cell}
    {byte : Byte} (member : (offset,byte) ∈ fullHeapCellWrites base index cell) :
    ∃ j, j < 4 ∧ offset = base+4*index+j := by
  simp only [fullHeapCellWrites,List.mem_map] at member
  obtain ⟨pair,pairMember,pairEq⟩ := member
  rcases pair with ⟨value,j⟩
  simp only [Prod.mk.injEq] at pairEq
  refine ⟨j,?_,pairEq.1.symm⟩
  have bound := List.snd_lt_of_mem_zipIdx pairMember
  simp [wordBytes] at bound
  exact bound

theorem fullHeapWrites_range {base : Nat} {heap : Array Cell}
    {offset : Nat} {byte : Byte} (member : (offset,byte) ∈ fullHeapWrites base heap) :
    base ≤ offset ∧ offset < base+4*heap.size := by
  simp only [fullHeapWrites,List.mem_flatten] at member
  obtain ⟨cellWrites,cellWritesMember,member⟩ := member
  simp only [List.mem_map] at cellWritesMember
  obtain ⟨pair,pairMember,rfl⟩ := cellWritesMember
  rcases pair with ⟨cell,index⟩
  obtain ⟨j,jBound,rfl⟩ := fullHeapCellWrites_offset member
  have indexBound := List.snd_lt_of_mem_zipIdx pairMember
  simp only [Array.length_toList] at indexBound
  omega

theorem fullHeapWrites_offsetUnique (base : Nat) (heap : Array Cell) :
    OffsetUnique (fullHeapWrites base heap) := by
  intro first second firstMember secondMember offsetEq
  simp only [fullHeapWrites,List.mem_flatten] at firstMember secondMember
  obtain ⟨firstWrites,firstWritesMember,firstMember⟩ := firstMember
  obtain ⟨secondWrites,secondWritesMember,secondMember⟩ := secondMember
  simp only [List.mem_map] at firstWritesMember secondWritesMember
  obtain ⟨firstPair,firstPairMember,rfl⟩ := firstWritesMember
  obtain ⟨secondPair,secondPairMember,rfl⟩ := secondWritesMember
  rcases firstPair with ⟨firstCell,firstIndex⟩
  rcases secondPair with ⟨secondCell,secondIndex⟩
  simp only [fullHeapCellWrites,List.mem_map] at firstMember secondMember
  obtain ⟨firstBytePair,firstByteMember,firstEq⟩ := firstMember
  obtain ⟨secondBytePair,secondByteMember,secondEq⟩ := secondMember
  rcases firstBytePair with ⟨firstValue,firstJ⟩
  rcases secondBytePair with ⟨secondValue,secondJ⟩
  have firstJBound := List.snd_lt_of_mem_zipIdx firstByteMember
  have secondJBound := List.snd_lt_of_mem_zipIdx secondByteMember
  simp [wordBytes] at firstJBound secondJBound
  have firstOffset : first.1 = base+4*firstIndex+firstJ := by
    simpa using congrArg Prod.fst firstEq.symm
  have secondOffset : second.1 = base+4*secondIndex+secondJ := by
    simpa using congrArg Prod.fst secondEq.symm
  have indices : firstIndex = secondIndex ∧ firstJ = secondJ := by
    omega
  rcases indices with ⟨rfl,rfl⟩
  have cells : firstCell = secondCell := by
    rw [List.mem_zipIdx_iff_getElem?] at firstPairMember secondPairMember
    rw [firstPairMember] at secondPairMember
    exact Option.some.inj secondPairMember
  subst secondCell
  have values : firstValue = secondValue := by
    rw [List.mem_zipIdx_iff_getElem?] at firstByteMember secondByteMember
    rw [firstByteMember] at secondByteMember
    exact Option.some.inj secondByteMember
  subst secondValue
  exact firstEq.symm.trans secondEq

/-- Range theorem stated directly over the production heap-data helper. -/
theorem heapDataBytes_range {base : Nat} {heap : Array Cell}
    {offset : Nat} {byte : Byte}
    (member : (offset,byte) ∈ Full.heapDataBytes base heap) :
    base ≤ offset ∧ offset < base+4*heap.size := by
  rw [heapDataBytes_eq_fullHeapWrites] at member
  exact fullHeapWrites_range member

/-- Offset uniqueness stated directly over the production heap-data helper. -/
theorem heapDataBytes_offsetUnique (base : Nat) (heap : Array Cell) :
    OffsetUnique (Full.heapDataBytes base heap) := by
  rw [heapDataBytes_eq_fullHeapWrites]
  exact fullHeapWrites_offsetUnique base heap

/-- Symbol writes below the heap base compose with the four-byte-per-cell heap
    encoding without introducing a duplicate offset. -/
theorem offsetUnique_symbol_append_heap {symbols : List (Nat × Byte)}
    {base : Nat} {heap : Array Cell}
    (symbolsUnique : OffsetUnique symbols)
    (symbolsBelow : ∀ write, write ∈ symbols → write.1 < base) :
    OffsetUnique (symbols ++ fullHeapWrites base heap) := by
  apply OffsetUnique.append symbolsUnique (fullHeapWrites_offsetUnique base heap)
  exact offsetDisjoint_of_ranges symbolsBelow
    (fun write member => (fullHeapWrites_range member).1)

/-- The exact source-data normal form needed after the second `symbolBytes`
    call in `Full.compileWithSymbols`. -/
theorem fullCompileSourceData_offsetUnique {symbols : List (Nat × Byte)}
    {heap : Array Cell}
    (symbolsUnique : OffsetUnique symbols)
    (symbolsBelowHeap : ∀ write, write ∈ symbols → write.1 < 32768) :
    OffsetUnique (symbols ++ fullHeapWrites 32768 heap) :=
  offsetUnique_symbol_append_heap symbolsUnique symbolsBelowHeap

/-- The two bytes written by one iteration of `compileImage`'s final
    boundary-word loop. -/
def fullBoundaryWordWrites (offset value : Nat) : List (Nat × Byte) :=
  (wordBytes value).zipIdx.map
    (fun (byte,index) => (offset+index,BitVec.ofNat 8 byte))

/-- Pure normal form of the two final boundary-word writes in `compileImage`. -/
def fullBoundaryWrites (stackBottom heapLimit : Nat) : List (Nat × Byte) :=
  fullBoundaryWordWrites 65532 (stackBottom+32) ++
    fullBoundaryWordWrites 65534 (heapLimit-4)

theorem boundaryDataWrites_eq_fullBoundaryWrites (stackBottom heapLimit : Nat) :
    Full.boundaryDataWrites stackBottom heapLimit =
      fullBoundaryWrites stackBottom heapLimit := by
  simp [Full.boundaryDataWrites,fullBoundaryWrites,fullBoundaryWordWrites]

theorem fullBoundaryWordWrites_range {base value offset : Nat} {byte : Byte}
    (member : (offset,byte) ∈ fullBoundaryWordWrites base value) :
    base ≤ offset ∧ offset < base+2 := by
  simp only [fullBoundaryWordWrites,List.mem_map] at member
  obtain ⟨pair,pairMember,pairEq⟩ := member
  rcases pair with ⟨sourceByte,index⟩
  have indexBound := List.snd_lt_of_mem_zipIdx pairMember
  simp [wordBytes] at indexBound
  simp only [Prod.mk.injEq] at pairEq
  omega

theorem fullBoundaryWordWrites_offsetUnique (base value : Nat) :
    OffsetUnique (fullBoundaryWordWrites base value) := by
  simpa [fullBoundaryWordWrites,indexedByteWrites,List.map_map,
    Function.comp_def] using
    (indexedByteWrites_offsetUnique (wordBytes value)).addBase base

theorem fullBoundaryWrites_range {stackBottom heapLimit offset : Nat}
    {byte : Byte} (member :
      (offset,byte) ∈ fullBoundaryWrites stackBottom heapLimit) :
    65532 ≤ offset ∧ offset < 65536 := by
  simp only [fullBoundaryWrites,List.mem_append] at member
  rcases member with stackMember|heapMember
  · have range := fullBoundaryWordWrites_range stackMember
    omega
  · have range := fullBoundaryWordWrites_range heapMember
    omega

theorem fullBoundaryWrites_offsetUnique (stackBottom heapLimit : Nat) :
    OffsetUnique (fullBoundaryWrites stackBottom heapLimit) := by
  apply OffsetUnique.append
    (fullBoundaryWordWrites_offsetUnique 65532 (stackBottom+32))
    (fullBoundaryWordWrites_offsetUnique 65534 (heapLimit-4))
  exact offsetDisjoint_of_ranges
    (fun write member => (fullBoundaryWordWrites_range member).2)
    (fun write member => (fullBoundaryWordWrites_range member).1)

theorem boundaryDataWrites_range {stackBottom heapLimit offset : Nat}
    {byte : Byte} (member :
      (offset,byte) ∈ Full.boundaryDataWrites stackBottom heapLimit) :
    65532 ≤ offset ∧ offset < 65536 := by
  rw [boundaryDataWrites_eq_fullBoundaryWrites] at member
  exact fullBoundaryWrites_range member

theorem boundaryDataWrites_offsetUnique (stackBottom heapLimit : Nat) :
    OffsetUnique (Full.boundaryDataWrites stackBottom heapLimit) := by
  rw [boundaryDataWrites_eq_fullBoundaryWrites]
  exact fullBoundaryWrites_offsetUnique stackBottom heapLimit

/-- Source data strictly below the reserved final four bytes can be extended
    with both boundary words without introducing a duplicate offset. -/
theorem OffsetUnique.appendFullBoundaryWrites {source : List (Nat × Byte)}
    {stackBottom heapLimit : Nat} (sourceUnique : OffsetUnique source)
    (sourceBelow : ∀ write, write ∈ source → write.1 < 65532) :
    OffsetUnique (source ++ fullBoundaryWrites stackBottom heapLimit) := by
  apply OffsetUnique.append sourceUnique
    (fullBoundaryWrites_offsetUnique stackBottom heapLimit)
  exact offsetDisjoint_of_ranges sourceBelow
    (fun write member => (fullBoundaryWrites_range member).1)

/-- Every offset remains a 16-bit address after appending the two reserved
    boundary words. -/
theorem offset_lt_of_mem_append_fullBoundaryWrites
    {source : List (Nat × Byte)} {stackBottom heapLimit offset : Nat}
    {byte : Byte}
    (sourceBelow : ∀ write, write ∈ source → write.1 < 65532)
    (member : (offset,byte) ∈
      source ++ fullBoundaryWrites stackBottom heapLimit) :
    offset < 65536 := by
  simp only [List.mem_append] at member
  rcases member with sourceMember|boundaryMember
  · exact Nat.lt_trans (sourceBelow (offset,byte) sourceMember) (by omega)
  · exact (fullBoundaryWrites_range boundaryMember).2

/-- Direct bridge from the stronger uniqueness property used here to the
    loader's public same-address/same-byte contract. -/
theorem loadImageWritesConsistent_of_offsetUnique (image : Image)
    (unique : OffsetUnique (loadImageWrites image)) :
    LoadImageWritesConsistent image := by
  intro address first second firstMember secondMember
  exact unique.byte_eq firstMember secondMember

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.OffsetUnique.append
#print axioms SlispCompiler.Correctness.OffsetUnique.appendCompatible
#print axioms SlispCompiler.Correctness.indexedByteWrites_offsetUnique
#print axioms SlispCompiler.Correctness.pinnedSource_offsetUnique
#print axioms SlispCompiler.Correctness.fullHeapWrites_range
#print axioms SlispCompiler.Correctness.fullHeapWrites_offsetUnique
#print axioms SlispCompiler.Correctness.heapDataBytes_eq_fullHeapWrites
#print axioms SlispCompiler.Correctness.heapDataBytes_range
#print axioms SlispCompiler.Correctness.heapDataBytes_offsetUnique
#print axioms SlispCompiler.Correctness.offsetUnique_symbol_append_heap
#print axioms SlispCompiler.Correctness.fullCompileSourceData_offsetUnique
#print axioms SlispCompiler.Correctness.fullBoundaryWordWrites_offsetUnique
#print axioms SlispCompiler.Correctness.boundaryDataWrites_eq_fullBoundaryWrites
#print axioms SlispCompiler.Correctness.boundaryDataWrites_range
#print axioms SlispCompiler.Correctness.boundaryDataWrites_offsetUnique
#print axioms SlispCompiler.Correctness.fullBoundaryWrites_range
#print axioms SlispCompiler.Correctness.fullBoundaryWrites_offsetUnique
#print axioms SlispCompiler.Correctness.OffsetUnique.appendFullBoundaryWrites
#print axioms SlispCompiler.Correctness.offset_lt_of_mem_append_fullBoundaryWrites
#print axioms SlispCompiler.Correctness.loadImageWritesConsistent_of_offsetUnique
