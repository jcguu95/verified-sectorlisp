import Wasm.MemoryList

namespace SectorLisp.WasmBridge
open Wasm

/-- Extensional byte view of the actual finite sparse linear memory. -/
def memoryView (m : MemoryList) : Nat → Byte := fun a => (m.memLookup a).getD 0

theorem update_exists (m : MemoryList) (a : Nat) (b : Byte)
    (ha : a < m.lengthMem) : ∃ m', m.memUpdate a b = some m' := by
  unfold MemoryList.memUpdate
  split
  · exact ⟨_, rfl⟩
  · contradiction

theorem update_length {m m' : MemoryList} {a : Nat} {b : Byte}
    (h : m.memUpdate a b = some m') : m'.lengthMem = m.lengthMem := by
  simpa using congrArg List.length (MemoryList.data_update h)

theorem update_lookup_same {m m' : MemoryList} {a : Nat} {b : Byte}
    (h : m.memUpdate a b = some m') (ha : a < m.lengthMem) :
    m'.memLookup a = some b := by
  rw [← MemoryList.data_getElem?, MemoryList.data_update h]
  exact List.getElem?_set_self (by simpa using ha)

theorem update_lookup_other {m m' : MemoryList} {a j : Nat} {b : Byte}
    (h : m.memUpdate a b = some m') (hj : a ≠ j) :
    m'.memLookup j = m.memLookup j := by
  rw [← MemoryList.data_getElem?, MemoryList.data_update h,
    List.getElem?_set_ne hj, MemoryList.data_getElem?]

theorem update_view_same {m m' : MemoryList} {a : Nat} {b : Byte}
    (h : m.memUpdate a b = some m') (ha : a < m.lengthMem) :
    memoryView m' a = b := by
  simp [memoryView, update_lookup_same h ha]

theorem update_view_other {m m' : MemoryList} {a j : Nat} {b : Byte}
    (h : m.memUpdate a b = some m') (hj : a ≠ j) :
    memoryView m' j = memoryView m j := by
  simp only [memoryView, update_lookup_other h hj]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.update_exists
#print axioms SectorLisp.WasmBridge.update_length
#print axioms SectorLisp.WasmBridge.update_lookup_same
#print axioms SectorLisp.WasmBridge.update_lookup_other
#print axioms SectorLisp.WasmBridge.update_view_same
#print axioms SectorLisp.WasmBridge.update_view_other
