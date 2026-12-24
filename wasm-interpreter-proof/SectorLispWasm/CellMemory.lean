import SectorLispWasm.WordMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The two ordered word stores in runtime-core.wat's allocation routine. -/
def cellMemory (m : Memory) (a : Nat) (p q : Ptr) : Memory :=
  wordMemory (wordMemory m (cellAddress a) (runtimeWord p))
    (cellAddress a+4) (runtimeWord q)

theorem cellMemory_view (m : Memory) (a : Nat) (p q : Ptr)
    (h : cellAddress a+8 ≤ lengthMem m) :
    memoryView (cellMemory m a p q).data = storeCell (memoryView m.data) a p q := by
  have hfirst : cellAddress a+4 ≤ lengthMem m := by omega
  have hsecond : cellAddress a+4+4 ≤
      lengthMem (wordMemory m (cellAddress a) (runtimeWord p)) := by
    rw [wordMemory_length m _ _ hfirst]; omega
  unfold cellMemory storeCell
  rw [wordMemory_view _ _ _ hsecond, wordMemory_view _ _ _ hfirst]

theorem cellMemory_length (m : Memory) (a : Nat) (p q : Ptr)
    (h : cellAddress a+8 ≤ lengthMem m) : lengthMem (cellMemory m a p q) = lengthMem m := by
  have hfirst : cellAddress a+4 ≤ lengthMem m := by omega
  have hsecond : cellAddress a+4+4 ≤
      lengthMem (wordMemory m (cellAddress a) (runtimeWord p)) := by
    rw [wordMemory_length m _ _ hfirst]; omega
  unfold cellMemory
  rw [wordMemory_length _ _ _ hsecond, wordMemory_length _ _ _ hfirst]

theorem cellMemory_car (m : Memory) (a : Nat) (p q : Ptr)
    (h : cellAddress a+8 ≤ lengthMem m) :
    load32 (memoryView (cellMemory m a p q).data) (cellAddress a) = runtimeWord p := by
  rw [cellMemory_view m a p q h]
  exact load_storeCell_car _ _ _ _

theorem cellMemory_cdr (m : Memory) (a : Nat) (p q : Ptr)
    (h : cellAddress a+8 ≤ lengthMem m) :
    load32 (memoryView (cellMemory m a p q).data) (cellAddress a+4) = runtimeWord q := by
  rw [cellMemory_view m a p q h]
  exact load_storeCell_cdr _ _ _ _

theorem cellMemory_other (m : Memory) (a b : Nat) (p q : Ptr)
    (h : cellAddress a+8 ≤ lengthMem m) (hd : b ≠ a) :
    load32 (memoryView (cellMemory m a p q).data) (cellAddress b) =
      load32 (memoryView m.data) (cellAddress b) ∧
    load32 (memoryView (cellMemory m a p q).data) (cellAddress b+4) =
      load32 (memoryView m.data) (cellAddress b+4) := by
  rw [cellMemory_view m a p q h]
  exact storeCell_other p q hd

/-- Actual finite-memory cell updates preserve the typed source heap representation. -/
theorem heapStored_cellMemory {heap : Heap} {next : Nat} {m : Memory}
    (stored : HeapStored heap next (memoryView m.data)) (p q : Ptr)
    (h : cellAddress next+8 ≤ lengthMem m) :
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory m next p q).data) := by
  rw [cellMemory_view m next p q h]
  exact heapStored_alloc stored p q

/-- The first real store, with the runtime's zero offset. -/
theorem cell_store_car (s : StoreRecord) (f : Frame) (m : Memory) (a : Nat) (p : Ptr)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (fits : cellAddress a < 4294967296) (h : cellAddress a+4 ≤ lengthMem m) :
    Reduce s f [const32 (BitVec.ofNat 32 (cellAddress a)), const32 (runtimeWord p),
      .basic (.store .i32 none ⟨0,2,0⟩)]
      (updSMem s (updateListAt s.mems 0 (wordMemory m (cellAddress a) (runtimeWord p)))) f [] := by
  have hn : (BitVec.ofNat 32 (cellAddress a)).toNat = cellAddress a := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt fits
  simpa only [hn] using store_word_step s f m (BitVec.ofNat 32 (cellAddress a))
    (runtimeWord p) hf hm (by rwa [hn])

/-- The second real store, retaining the runtime's offset=4. -/
theorem cell_store_cdr (s : StoreRecord) (f : Frame) (m : Memory) (a : Nat) (q : Ptr)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (fits : cellAddress a < 4294967296) (h : cellAddress a+8 ≤ lengthMem m) :
    Reduce s f [const32 (BitVec.ofNat 32 (cellAddress a)), const32 (runtimeWord q),
      .basic (.store .i32 none ⟨0,2,4⟩)]
      (updSMem s (updateListAt s.mems 0 (wordMemory m (cellAddress a+4) (runtimeWord q)))) f [] := by
  have hn : (BitVec.ofNat 32 (cellAddress a)).toNat = cellAddress a := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt fits
  simpa only [hn] using store_word_step_offset s f m (BitVec.ofNat 32 (cellAddress a))
    (runtimeWord q) 4 hf hm (by rw [hn]; omega)

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.cellMemory_view

#print axioms SectorLisp.WasmBridge.cellMemory_length

#print axioms SectorLisp.WasmBridge.cellMemory_car

#print axioms SectorLisp.WasmBridge.cellMemory_cdr

#print axioms SectorLisp.WasmBridge.cellMemory_other

#print axioms SectorLisp.WasmBridge.heapStored_cellMemory

#print axioms SectorLisp.WasmBridge.cell_store_car

#print axioms SectorLisp.WasmBridge.cell_store_cdr
