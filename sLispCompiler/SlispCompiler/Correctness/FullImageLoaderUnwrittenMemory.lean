import SlispCompiler.Correctness.LoaderMemory

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86

/- The executable loader initializes unmentioned addresses to zero. Preserve
   this exact fact through ordered writes and BIOS setup; no simulated run
   or successful machine history is assumed. Aided by Muse Spark and Codex. -/
theorem applyWrites_get_none_of_address_absent
    (table : Std.HashMap Nat Byte) {writes : List (Nat × Byte)} {address : Nat}
    (current : table[address]?=none)
    (absent : ∀ selected byte, (selected,byte)∈writes → selected≠address) :
    (applyWrites table writes)[address]?=none := by
  induction writes generalizing table with
  | nil => exact current
  | cons write writes ih =>
    rcases write with ⟨selected,byte⟩
    apply ih
    · have different := absent selected byte List.mem_cons_self
      simpa [Std.HashMap.getElem?_insert,different] using current
    · intro later value member
      exact absent later value (List.mem_cons_of_mem _ member)

theorem loadImage_memory_of_no_write (image : Image) (address : Address)
    (absent : ∀ selected byte, (selected,byte)∈loadImageWrites image → selected≠address.toNat) :
    (loadImage image).memory address=0 := by
  have empty : (loadImageTable image)[address.toNat]?=none :=
    applyWrites_get_none_of_address_absent {} (by simp) absent
  change ((loadImageTable image)[address.toNat]?).getD 0=0
  rw [empty]
  rfl

theorem loadBiosImage_memory_of_no_write (image : Image) (address : Address)
    (free : address∉biosLoaderAddresses)
    (absent : ∀ selected byte, (selected,byte)∈loadImageWrites image → selected≠address.toNat) :
    (loadBiosImage image).memory address=0 := by
  rw [loadBiosImage_memory_frame image address free]
  exact loadImage_memory_of_no_write image address absent

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.applyWrites_get_none_of_address_absent
#print axioms SlispCompiler.Correctness.loadImage_memory_of_no_write
#print axioms SlispCompiler.Correctness.loadBiosImage_memory_of_no_write
