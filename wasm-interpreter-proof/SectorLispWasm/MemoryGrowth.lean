import SectorLispWasm.WordMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Exact finite memory produced by successful Core memory.grow. -/
def grownMemory (m : Memory) (delta : Nat) : Memory :=
  {data := m.data.memGrow (delta*pageSize),
   type := {m.type with limits := {m.type.limits with min := memSize m+delta}}}

theorem memory_grow_success (m : Memory) (delta : Nat)
    (capacity : memSize m+delta ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (memSize m+delta ≤ ·) = true) :
    memGrow m delta = some (grownMemory m delta) := by
  simp [memGrow,grownMemory,capacity,maximum]

theorem grownMemory_length (m : Memory) (delta : Nat) :
    lengthMem (grownMemory m delta) = lengthMem m+delta*pageSize := rfl

/-- Growing memory appends zero bytes, preserving its total byte view at every address. -/
theorem grownMemory_view (m : Memory) (delta : Nat) :
    memoryView (grownMemory m delta).data = memoryView m.data := by
  funext a
  simp only [grownMemory,memoryView,← MemoryList.data_getElem?,MemoryList.data_grow]
  by_cases h : a < m.data.data.length
  · rw [List.getElem?_append_left h]
  · have ho : m.data.data[a]? = none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_append_right (by omega),ho]
    simp [List.getElem?_replicate]
    split <;> rfl

theorem heapStored_grownMemory {heap : Heap} {next : Nat} {m : Memory}
    (stored : HeapStored heap next (memoryView m.data)) (delta : Nat) :
    HeapStored heap next (memoryView (grownMemory m delta).data) := by
  rw [grownMemory_view]; exact stored

/-- Actual memory.size, with the concrete i32 memory type and whole-page length. -/
theorem memory_size_step (s : StoreRecord) (f : Frame) (m : Memory) (pages : Nat)
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (wholePages : lengthMem m = pages*pageSize) (fits : pages < 4294967296)
    (address : m.type.address = .i32) :
    Reduce s f [.basic (.currentMemory 0)] s f [const32 (BitVec.ofNat 32 pages)] := by
  have h : pages < 2^m.type.address.width := by simpa only [address,AddrType.width] using fits
  simpa only [address,AddrType.natValue,const32,Int.intOfZ,BitVec.ofInt_natCast] using
    Reduce.currentMemory 0 m binding found wholePages h

/-- The successful actual memory.grow step returns the previous page count. -/
theorem memory_grow_step (s : StoreRecord) (f : Frame) (m : Memory) (delta : Nat)
    (binding : f.inst.memory[0]? = some 0) (found : s.mems[0]? = some m)
    (deltaFits : delta < 4294967296) (oldFits : memSize m < 4294967296)
    (capacity : memSize m+delta ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (memSize m+delta ≤ ·) = true) :
    Reduce s f [const32 (BitVec.ofNat 32 delta),.basic (.growMemory 0)]
      (updSMem s (updateListAt s.mems 0 (grownMemory m delta))) f
      [const32 (BitVec.ofNat 32 (memSize m))] := by
  have hd : (BitVec.ofNat 32 delta).toNat = delta := Nat.mod_eq_of_lt deltaFits
  have hg : memGrow m (AddressOperand.i32 (BitVec.ofNat 32 delta)).unsigned =
      some (grownMemory m delta) := by
    simpa only [AddressOperand.unsigned,hd] using memory_grow_success m delta capacity maximum
  simpa only [const32,AddressOperand.value,AddressOperand.unsigned,AddressOperand.result,AddressOperand.address,AddrType.natValue,hd,
    Int.intOfZ,BitVec.ofInt_natCast] using
    Reduce.growMemorySuccess (c := .i32 (BitVec.ofNat 32 delta)) (x := 0) m
      binding found rfl oldFits hg

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.memory_grow_success
#print axioms SectorLisp.WasmBridge.grownMemory_length
#print axioms SectorLisp.WasmBridge.grownMemory_view
#print axioms SectorLisp.WasmBridge.heapStored_grownMemory
#print axioms SectorLisp.WasmBridge.memory_size_step
#print axioms SectorLisp.WasmBridge.memory_grow_step
