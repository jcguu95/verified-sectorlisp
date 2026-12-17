import SlispCompiler.Correctness.Loader

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-- The executable loader's ordered byte writes, factored out for proofs. -/
def applyWrites (table : Std.HashMap Nat Byte) (writes : List (Nat × Byte)) :
    Std.HashMap Nat Byte :=
  writes.foldl (fun table write => table.insert write.1 write.2) table

/-- No two loader writes to the same physical address disagree. -/
def LoadImageWritesConsistent (image : Image) : Prop :=
  ∀ address first second,
    (address,first) ∈ loadImageWrites image →
    (address,second) ∈ loadImageWrites image → first = second

/-- The interrupt-vector and IRET-stub bytes installed by `loadBiosImage`. -/
def biosLoaderAddresses : List Address :=
  let keyboardVector := BitVec.ofNat 20 (4*22)
  let videoVector := BitVec.ofNat 20 (4*16)
  [videoVector,videoVector+1,videoVector+2,videoVector+3,
    physical 0xf000 (BitVec.ofNat 16 512),
    keyboardVector,keyboardVector+1,keyboardVector+2,keyboardVector+3,
    physical 0xf000 (BitVec.ofNat 16 256)]

/-- Exact arithmetic and separation obligations needed to lift loader writes
    through 20-bit addressing and BIOS setup.  The compiler must prove this
    structure for every successfully produced full image. -/
structure LoaderImageInvariant (image : Image) : Prop where
  consistent : LoadImageWritesConsistent image
  dataRange : ∀ offset byte, (offset,byte) ∈ image.dataBytes →
    16*image.layout.segment+offset < 1048576
  dataAddress : ∀ offset byte, (offset,byte) ∈ image.dataBytes →
    physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset) =
      BitVec.ofNat 20 (16*image.layout.segment+offset)
  dataFree : ∀ offset byte, (offset,byte) ∈ image.dataBytes →
    physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset) ∉
      biosLoaderAddresses
  runtimeRange : ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    16*image.executionSegment+offset < 1048576
  runtimeAddress : ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset) =
      BitVec.ofNat 20 (16*image.executionSegment+offset)
  runtimeFree : ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset) ∉
      biosLoaderAddresses
  codeRange : ∀ index byte, image.code[index]? = some byte →
    16*image.executionSegment+image.layout.codeStart+index < 1048576
  codeAddress : ∀ index byte, image.code[index]? = some byte →
    physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.layout.codeStart+index)) =
        BitVec.ofNat 20 (16*image.executionSegment+image.layout.codeStart+index)
  codeFree : ∀ index byte, image.code[index]? = some byte →
    physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (image.layout.codeStart+index)) ∉ biosLoaderAddresses

/-- A byte survives an ordered write list when every write to the same address
agrees on its value. Duplicate identical writes are intentionally allowed. -/
theorem applyWrites_get_of_address_absent (table : Std.HashMap Nat Byte)
    {writes : List (Nat × Byte)} {address : Nat} {byte : Byte}
    (current : table[address]? = some byte)
    (absent : ∀ writeAddress value, (writeAddress,value) ∈ writes →
      writeAddress ≠ address) :
    (applyWrites table writes)[address]? = some byte := by
  induction writes generalizing table with
  | nil => exact current
  | cons write writes ih =>
      rcases write with ⟨writeAddress,value⟩
      apply ih
      · have different := absent writeAddress value (by simp)
        simpa [Std.HashMap.getElem?_insert,different] using current
      · intro laterAddress laterValue member
        exact absent laterAddress laterValue (by simp [member])

theorem applyWrites_get_of_mem_consistent (table : Std.HashMap Nat Byte)
    {writes : List (Nat × Byte)} {address : Nat} {byte : Byte}
    (member : (address,byte) ∈ writes)
    (consistent : ∀ value, (address,value) ∈ writes → value=byte) :
    (applyWrites table writes)[address]? = some byte := by
  induction writes generalizing table with
  | nil => simp at member
  | cons write writes ih =>
      rcases write with ⟨writeAddress,value⟩
      simp only [List.mem_cons] at member consistent
      simp only [applyWrites,List.foldl_cons]
      by_cases tailMember : (address,byte) ∈ writes
      · apply ih (table := table.insert writeAddress value) tailMember
        intro laterValue laterMember
        exact consistent laterValue (Or.inr laterMember)
      · have head : (writeAddress,value)=(address,byte) :=
          (member.resolve_right tailMember).symm
        rcases Prod.mk.inj head with ⟨rfl,rfl⟩
        apply applyWrites_get_of_address_absent
        · simp
        · intro laterAddress laterValue laterMember same
          subst laterAddress
          have valueEq := consistent laterValue (Or.inr laterMember)
          subst laterValue
          exact tailMember laterMember

/-- Every consistent in-range write is observable in the executable loader's
    resulting memory. -/
theorem loadImage_memory_of_write (image : Image) {address : Nat} {byte : Byte}
    (inRange : address < 1048576)
    (member : (address,byte) ∈ loadImageWrites image)
    (consistent : LoadImageWritesConsistent image) :
    (loadImage image).memory (BitVec.ofNat 20 address) = byte := by
  have stored : (loadImageTable image)[address]? = some byte := by
    apply applyWrites_get_of_mem_consistent (table := {}) member
    intro value valueMember
    exact consistent address value byte valueMember member
  have addressMod : address % 1048576 = address := Nat.mod_eq_of_lt inRange
  change ((loadImageTable image)[address % 1048576]?).getD 0 = byte
  rw [addressMod,stored]
  rfl

/-- BIOS setup changes only its two interrupt vectors and two IRET stubs. -/
theorem loadBiosImage_memory_frame (image : Image) (address : Address)
    (free : address ∉ biosLoaderAddresses) :
    (loadBiosImage image).memory address = (loadImage image).memory address := by
  have h64 : address ≠ BitVec.ofNat 20 64 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h65 : address ≠ BitVec.ofNat 20 65 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h66 : address ≠ BitVec.ofNat 20 66 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h67 : address ≠ BitVec.ofNat 20 67 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h88 : address ≠ BitVec.ofNat 20 88 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h89 : address ≠ BitVec.ofNat 20 89 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h90 : address ≠ BitVec.ofNat 20 90 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h91 : address ≠ BitVec.ofNat 20 91 := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have hStub16 : address ≠ physical 0xf000 (BitVec.ofNat 16 512) := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have hStub22 : address ≠ physical 0xf000 (BitVec.ofNat 16 256) := by
    intro same
    apply free
    subst address
    simp [biosLoaderAddresses,physical]
  have h983552 : address ≠ BitVec.ofNat 20 983552 := by
    simpa [physical] using hStub16
  have h983296 : address ≠ BitVec.ofNat 20 983296 := by
    simpa [physical] using hStub22
  simp [loadBiosImage,setMemory,write16,storeByte,physical,
    h64,h65,h66,h67,h88,h89,h90,h91,h983552,h983296]

theorem loadBiosImage_data (image : Image) (invariant : LoaderImageInvariant image) :
    DataBytesLoaded image (loadBiosImage image) := by
  intro offset byte member
  have writeMember :
      (16*image.layout.segment+offset,byte) ∈ loadImageWrites image := by
    simp [loadImageWrites,member]
  rw [loadBiosImage_memory_frame image _ (invariant.dataFree offset byte member)]
  rw [invariant.dataAddress offset byte member]
  exact loadImage_memory_of_write image (invariant.dataRange offset byte member)
    writeMember invariant.consistent

theorem loadBiosImage_runtime (image : Image) (invariant : LoaderImageInvariant image) :
    RuntimePatchesLoaded image (loadBiosImage image) := by
  intro offset byte member
  have writeMember :
      (16*image.executionSegment+offset,byte) ∈ loadImageWrites image := by
    simp [loadImageWrites,member]
  rw [loadBiosImage_memory_frame image _ (invariant.runtimeFree offset byte member)]
  rw [invariant.runtimeAddress offset byte member]
  exact loadImage_memory_of_write image (invariant.runtimeRange offset byte member)
    writeMember invariant.consistent

theorem loadBiosImage_code (image : Image) (invariant : LoaderImageInvariant image) :
    CodeBytesLoaded image (loadBiosImage image) := by
  intro index byte selected
  have zipped : (byte,index) ∈ image.code.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 selected
  have writeMember :
      (16*image.executionSegment+image.layout.codeStart+index,byte) ∈
        loadImageWrites image := by
    simp [loadImageWrites]
    refine Or.inr (Or.inr ?_)
    exact ⟨byte,index,zipped,by omega,rfl⟩
  rw [loadBiosImage_memory_frame image _ (invariant.codeFree index byte selected)]
  rw [invariant.codeAddress index byte selected]
  exact loadImage_memory_of_write image (invariant.codeRange index byte selected)
    writeMember invariant.consistent

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.applyWrites_get_of_mem_consistent
#print axioms SlispCompiler.Correctness.loadImage_memory_of_write
#print axioms SlispCompiler.Correctness.loadBiosImage_memory_frame
#print axioms SlispCompiler.Correctness.loadBiosImage_data
#print axioms SlispCompiler.Correctness.loadBiosImage_runtime
#print axioms SlispCompiler.Correctness.loadBiosImage_code
