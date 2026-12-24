import Wasm.Operations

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

/-- The actual Wasm little-endian serializer/deserializer roundtrip for i32. -/
theorem i32_roundtrip (w : I32) :
    wasmDeserialise (bits (.int32 w)) .i32 = .int32 w := by
  have h0 : (0 : Int) ≤ w.toNat := by omega
  have hlt : (w.toNat : Int) < 2 ^ (8 * 4) := by
    have hb := w.isLt
    change w.toNat < 4294967296 at hb
    omega
  simp only [wasmDeserialise, bits, serialiseI32,
    decode_encode_int_of_lt h0 hlt]
  simp

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.update_exists
#print axioms SectorLisp.WasmBridge.update_length
#print axioms SectorLisp.WasmBridge.update_lookup_same
#print axioms SectorLisp.WasmBridge.update_lookup_other
#print axioms SectorLisp.WasmBridge.update_view_same
#print axioms SectorLisp.WasmBridge.update_view_other

#print axioms SectorLisp.WasmBridge.i32_roundtrip
