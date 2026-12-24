import SectorLispWasm.ByteMemory

namespace SectorLisp.WasmBridge
open Wasm

/-- One physical byte update with the exact original memory type. -/
def byteMemory (m : Memory) (address : Nat) (byte : Byte) : Memory :=
  ⟨MemoryList.ofBytes (m.data.data.take address ++ [byte] ++ m.data.data.drop (address+1)),m.type⟩

/-- The actual packed i32.store8 serializes only the low byte. -/
theorem store_byte (m : Memory) (address : Nat) (word : I32)
    (room : address+1 ≤ lengthMem m) :
    storePacked m address 0 (bits (.int32 word)) 1 =
      some (byteMemory m address (BitVec.ofNat 8 word.toNat)) := by
  change store m address 0 (bits (.int32 word)) 1 = _
  rw [IrisWasm.store_eq]
  simp only [Nat.add_zero,ite_eq_left room,bits_i32_expansion,bytesTakefill,List.take,
    byteMemory]

theorem byteMemory_length (m : Memory) (address : Nat) (byte : Byte)
    (room : address+1 ≤ lengthMem m) : lengthMem (byteMemory m address byte) = lengthMem m := by
  simp only [byteMemory,lengthMem,MemoryList.length_ofBytes,List.length_append,List.length_take,
    MemoryList.length_data,List.length_cons,List.length_nil,List.length_drop]
  unfold lengthMem at room
  omega

/-- The byte view changes only at the physical store address. -/
theorem byteMemory_view (m : Memory) (address : Nat) (byte : Byte)
    (room : address+1 ≤ lengthMem m) :
    memoryView (byteMemory m address byte).data = fun index => if index=address then byte else memoryView m.data index := by
  funext index
  have addressBound : address ≤ m.data.data.length := by
    rw [MemoryList.length_data]; unfold lengthMem at room; omega
  simp only [memoryView,←MemoryList.data_getElem?,byteMemory,MemoryList.data_ofBytes,
    List.getElem?_append,List.length_append,List.length_take,List.length_cons,List.length_nil,
    List.getElem?_take,List.getElem?_drop,List.getElem?_cons,List.getElem?_nil,Nat.min_eq_left addressBound]
  grind

/-- Actual store8 execution under concrete module-memory bindings and physical capacity. -/
theorem store_byte_step (s : StoreRecord) (f : Frame) (m : Memory) (address word : I32)
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (room : address.toNat+1 ≤ lengthMem m) :
    Reduce s f [const32 address,const32 word,.basic (.store .i32 (some .i8) ⟨0,0,0⟩)]
      (updSMem s (updateListAt s.mems 0 (byteMemory m address.toNat (BitVec.ofNat 8 word.toNat)))) f [] :=
  Reduce.storePackedSuccess (v := .int32 word) (t := .i32) (tp := .i8) (k := .i32 address)
    (ma := ⟨0,0,0⟩) m rfl rfl binding found (store_byte m address.toNat word room)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.store_byte
#print axioms SectorLisp.WasmBridge.byteMemory_length
#print axioms SectorLisp.WasmBridge.byteMemory_view
#print axioms SectorLisp.WasmBridge.store_byte_step
