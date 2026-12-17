import SlispCompiler.Correctness.LoaderMemory

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-! Arithmetic facts used to turn the full compiler's fixed data/code
segments and offset bounds into the address clauses of
`LoaderImageInvariant`.  These lemmas do not assume compiler success. -/

theorem bootData_range {offset : Nat} (offsetWord : offset < 65536) :
    16*0x7c0+offset < 1048576 := by omega

theorem fullCode_range {offset : Nat} (offsetWord : offset < 65536) :
    16*0x2000+offset < 1048576 := by omega

theorem bootData_physical {offset : Nat} (offsetWord : offset < 65536) :
    physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 offset) =
      BitVec.ofNat 20 (16*0x7c0+offset) :=
  physical_ofNat_no_wrap (by omega) offsetWord (bootData_range offsetWord)

theorem fullCode_physical {offset : Nat} (offsetWord : offset < 65536) :
    physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset) =
      BitVec.ofNat 20 (16*0x2000+offset) :=
  physical_ofNat_no_wrap (by omega) offsetWord (fullCode_range offsetWord)

theorem biosLoaderAddress_range {address : Address}
    (reserved : address ∈ biosLoaderAddresses) :
    address.toNat < 100 ∨ 900000 < address.toNat := by
  simp [biosLoaderAddresses,physical] at reserved
  rcases reserved with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp

theorem bootData_bios_free {offset : Nat} (offsetWord : offset < 65536) :
    physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 offset) ∉
      biosLoaderAddresses := by
  rw [bootData_physical offsetWord]
  intro reserved
  have separated := biosLoaderAddress_range reserved
  simp at separated
  omega

theorem fullCode_bios_free {offset : Nat} (offsetWord : offset < 65536) :
    physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset) ∉
      biosLoaderAddresses := by
  rw [fullCode_physical offsetWord]
  intro reserved
  have separated := biosLoaderAddress_range reserved
  simp at separated
  omega

/-- Mapping a zero-based `zipIdx` cannot manufacture an out-of-range offset. -/
theorem offset_lt_of_mem_map_zipIdx {α β : Type} {bytes : List α}
    {encode : α → β} {offset : Nat} {value : β}
    (member : (offset,value) ∈
      bytes.zipIdx.map (fun (byte,index) => (index,encode byte))) :
    offset < bytes.length := by
  simp only [List.mem_map] at member
  obtain ⟨pair,pairMember,pairEquality⟩ := member
  rcases pair with ⟨byte,index⟩
  simp only [Prod.mk.injEq] at pairEquality
  rcases pairEquality with ⟨rfl,rfl⟩
  exact List.snd_lt_of_mem_zipIdx pairMember

theorem offset_lt_of_mem_flatten_singleton_zipIdx {α β : Type} {bytes : List α}
    {encode : α → β} {base offset : Nat} {value : β}
    (member : (offset,value) ∈
      (bytes.zipIdx.map fun (byte,index) => [(base+index,encode byte)]).flatten) :
    offset < base + bytes.length := by
  simp only [List.mem_flatten] at member
  obtain ⟨singleton,singletonMember,valueMember⟩ := member
  simp only [List.mem_map] at singletonMember
  obtain ⟨pair,pairMember,rfl⟩ := singletonMember
  rcases pair with ⟨byte,index⟩
  simp only [List.mem_singleton] at valueMember
  rcases Prod.mk.inj valueMember with ⟨rfl,rfl⟩
  have indexBound := List.snd_lt_of_mem_zipIdx pairMember
  omega

/-- Offset bound for the exact data-list shape returned by `compileImage`,
    assuming only the bound checked for its source data. -/
theorem fullDataOffsets
    {sourceData : List (Nat × Byte)} {stackBottom heapLimit offset : Nat}
    {byte : Byte}
    (sourceBound : ∀ sourceOffset sourceByte,
      (sourceOffset,sourceByte) ∈ sourceData → sourceOffset < 65536)
    (member : (offset,byte) ∈
      (Binary.bytes.take 471).zipIdx.map
          (fun (value,index) => (index,BitVec.ofNat 8 value)) ++
        sourceData ++
        ((wordBytes (stackBottom+32)).zipIdx.map
          (fun (value,index) => [(65532+index,BitVec.ofNat 8 value)])).flatten ++
        ((wordBytes (heapLimit-4)).zipIdx.map
          (fun (value,index) => [(65534+index,BitVec.ofNat 8 value)])).flatten) :
    offset < 65536 := by
  simp only [List.mem_append] at member
  rcases member with hPrefixSourceStack|hHeapLimit
  · rcases hPrefixSourceStack with hPrefixSource|hStackLimit
    · rcases hPrefixSource with hPrefix|hSource
      · have bound := offset_lt_of_mem_map_zipIdx hPrefix
        have taken : (Binary.bytes.take 471).length ≤ 471 := List.length_take_le _ _
        omega
      · exact sourceBound offset byte hSource
    · have bound := offset_lt_of_mem_flatten_singleton_zipIdx hStackLimit
      simp [wordBytes] at bound
      omega
  · have bound := offset_lt_of_mem_flatten_singleton_zipIdx hHeapLimit
    simp [wordBytes] at bound
    omega

/-- Offset bound for the exact runtime-list shape returned by `compileImage`.
    The mutable patch loop uses `Array.set!`, so its final array retains the
    original pinned-runtime size; this lemma isolates the remaining size fact. -/
theorem fullRuntimeOffsets {runtime : Array Nat} {offset : Nat} {byte : Byte}
    (runtimeBound : runtime.size ≤ 65536)
    (member : (offset,byte) ∈ runtime.toList.zipIdx.map
      (fun (value,index) => (index,BitVec.ofNat 8 value))) :
    offset < 65536 := by
  have offsetBound := offset_lt_of_mem_map_zipIdx member
  simp only [Array.length_toList] at offsetBound
  omega

theorem codeOffset_lt {code : List Byte} {codeStart index : Nat} {byte : Byte}
    (codeBound : codeStart+code.length ≤ 65536)
    (selected : code[index]? = some byte) :
    codeStart+index < 65536 := by
  have indexBound : index < code.length := (List.getElem?_eq_some_iff.mp selected).1
  omega

theorem executionSegment_eq_full {image : Image}
    (codeSegment : image.codeSegment = 0x2000) :
    image.executionSegment = 0x2000 := by
  simp [Image.executionSegment,codeSegment]

/-- The small compiler-facing address contract from which all range,
    physical-address and BIOS-separation fields follow. -/
structure FullLoaderAddressFacts (image : Image) : Prop where
  dataSegment : image.layout.segment = 0x7c0
  executionSegment : image.executionSegment = 0x2000
  dataOffsets : ∀ offset byte, (offset,byte) ∈ image.dataBytes → offset < 65536
  runtimeOffsets : ∀ offset byte, (offset,byte) ∈ image.runtimeCode → offset < 65536
  codeBound : image.layout.codeStart + image.code.length ≤ 65536

theorem loaderImageInvariant_of_fullAddressFacts (image : Image)
    (facts : FullLoaderAddressFacts image)
    (consistent : LoadImageWritesConsistent image) :
    LoaderImageInvariant image where
  consistent := consistent
  dataRange offset byte member := by
    rw [facts.dataSegment]
    exact bootData_range (facts.dataOffsets offset byte member)
  dataAddress offset byte member := by
    rw [facts.dataSegment]
    exact bootData_physical (facts.dataOffsets offset byte member)
  dataFree offset byte member := by
    rw [facts.dataSegment]
    exact bootData_bios_free (facts.dataOffsets offset byte member)
  runtimeRange offset byte member := by
    rw [facts.executionSegment]
    exact fullCode_range (facts.runtimeOffsets offset byte member)
  runtimeAddress offset byte member := by
    rw [facts.executionSegment]
    exact fullCode_physical (facts.runtimeOffsets offset byte member)
  runtimeFree offset byte member := by
    rw [facts.executionSegment]
    exact fullCode_bios_free (facts.runtimeOffsets offset byte member)
  codeRange index byte selected := by
    have offsetWord := codeOffset_lt facts.codeBound selected
    rw [facts.executionSegment]
    simpa [Nat.add_assoc] using fullCode_range offsetWord
  codeAddress index byte selected := by
    have offsetWord := codeOffset_lt facts.codeBound selected
    rw [facts.executionSegment]
    simpa [Nat.add_assoc] using fullCode_physical offsetWord
  codeFree index byte selected := by
    have offsetWord := codeOffset_lt facts.codeBound selected
    rw [facts.executionSegment]
    exact fullCode_bios_free offsetWord

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.bootData_bios_free
#print axioms SlispCompiler.Correctness.fullCode_bios_free
#print axioms SlispCompiler.Correctness.offset_lt_of_mem_map_zipIdx
#print axioms SlispCompiler.Correctness.fullDataOffsets
#print axioms SlispCompiler.Correctness.fullRuntimeOffsets
#print axioms SlispCompiler.Correctness.codeOffset_lt
#print axioms SlispCompiler.Correctness.loaderImageInvariant_of_fullAddressFacts
