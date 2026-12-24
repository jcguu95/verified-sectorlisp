import SectorLispWasm.CopyFinish
import SectorLisp.Staging

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual physical heap view: immutable source cells below base, adjusted fields in scratch cells.
This reuses the existing GC renumber function; it does not redefine logical collection. -/
def stagingHeap (src h : Heap) (mark base : Nat) : Heap := fun a =>
  if a < base then src a else
    (h a).map (fun c => (mapPtr (C.renumber mark base) c.1,mapPtr (C.renumber mark base) c.2))

theorem staging_heap_source (src h : Heap) (mark base a : Nat) (before : a < base) :
    stagingHeap src h mark base a = src a := by simp [stagingHeap,before]

theorem staging_heap_scratch (src h : Heap) (mark base a : Nat) (after : base ≤ a) :
    stagingHeap src h mark base a =
      (h a).map (fun c => (mapPtr (C.renumber mark base) c.1,mapPtr (C.renumber mark base) c.2)) := by
  simp [stagingHeap,show ¬a < base by omega]

/-- A logical physical allocation becomes exactly the runtime's preadjusted field allocation. -/
theorem staging_heap_write (src h : Heap) (mark base next : Nat) (p q : Ptr) (after : base ≤ next) :
    stagingHeap src (write h next (p,q)) mark base =
      write (stagingHeap src h mark base) next
        (mapPtr (C.renumber mark base) p,mapPtr (C.renumber mark base) q) := by
  funext a
  by_cases same : a = next
  · subst a
    simp [stagingHeap,write,show ¬next < base by omega]
  · simp [stagingHeap,write,same]

/-- Before copying starts, the physical view still represents every original allocated cell. -/
theorem staging_heap_initial (src h : Heap) (mark base : Nat) (m : Memory)
    (stored : HeapStored src base (memoryView m.data)) :
    HeapStored (stagingHeap src h mark base) base (memoryView m.data) := by
  intro a before
  obtain ⟨p,q,found,car,cdr⟩ := stored a before
  exact ⟨p,q,(staging_heap_source src h mark base a before).trans found,car,cdr⟩

/-- Original source fields remain raw in the physical representation while scratch grows. -/
theorem staging_source_fields (src h : Heap) (mark base next a : Nat) (m : Memory) (p q : Ptr)
    (stored : HeapStored (stagingHeap src h mark base) next (memoryView m.data))
    (before : a < base) (after : base ≤ next) (found : src a = some (p,q)) :
    load32 (memoryView m.data) (cellAddress a) = runtimeWord p ∧
    load32 (memoryView m.data) (cellAddress a+4) = runtimeWord q := by
  apply heapStored_fetch stored (by omega)
  exact (staging_heap_source src h mark base a before).trans found

/-- Actual allocated bytes match the same logical scratch write with adjusted pointers. -/
theorem staging_heap_cell_memory (src h : Heap) (mark base next : Nat) (m : Memory) (p q : Ptr)
    (stored : HeapStored (stagingHeap src h mark base) next (memoryView m.data))
    (after : base ≤ next) (capacity : cellAddress next+8 ≤ lengthMem m) :
    HeapStored (stagingHeap src (write h next (p,q)) mark base) (next+1)
      (memoryView (cellMemory m next (mapPtr (C.renumber mark base) p)
        (mapPtr (C.renumber mark base) q)).data) := by
  rw [staging_heap_write src h mark base next p q after]
  exact heapStored_cellMemory stored _ _ capacity

/-- The actual logical return formula is the existing collector's renumbered physical root. -/
theorem staging_root_adjustment (mark base next : Nat) (order : mark ≤ base) (after : base ≤ next) :
    mapPtr (C.renumber mark base) (.cell next) = .cell (mark+(next-base)) := by
  simp [mapPtr,C.renumber,show ¬next < mark by omega]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.staging_heap_source
#print axioms SectorLisp.WasmBridge.staging_heap_scratch
#print axioms SectorLisp.WasmBridge.staging_heap_write
#print axioms SectorLisp.WasmBridge.staging_heap_initial
#print axioms SectorLisp.WasmBridge.staging_source_fields
#print axioms SectorLisp.WasmBridge.staging_heap_cell_memory
#print axioms SectorLisp.WasmBridge.staging_root_adjustment
