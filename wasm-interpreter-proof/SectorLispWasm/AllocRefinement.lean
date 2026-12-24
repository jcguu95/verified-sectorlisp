import SectorLispWasm.Binary
import SectorLispWasm.Execution

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Instructions 19–24 of the alloc body decoded from the shipped binary. -/
def allocWriteFragment : List AdministrativeInstruction :=
  (AllocBody.body.drop 19 |>.take 6).map AdministrativeInstruction.basic

theorem alloc_write_fragment_exact : allocWriteFragment = localCellStores := by decide +kernel

/-- A fragment contract, not the complete alloc function: the caller supplies its actual
local state after address computation and the two guard calls. -/
theorem alloc_write_fragment_correct (s : StoreRecord) (f : Frame) (m : Memory)
    (heap : Heap) (next : Nat) (p q : Ptr)
    (stored : HeapStored heap next (memoryView m.data))
    (ha : f.locs[3]? = some (.int32 (BitVec.ofNat 32 (cellAddress next))))
    (hp : f.locs[0]? = some (.int32 (runtimeWord p)))
    (hq : f.locs[1]? = some (.int32 (runtimeWord q)))
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (fits : cellAddress next < 4294967296) (h : cellAddress next+8 ≤ lengthMem m) :
    ReduceTrans (s,f,allocWriteFragment)
      (updSMem s (updateListAt s.mems 0 (cellMemory m next p q)),f,[]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory m next p q).data) := by
  constructor
  · rw [alloc_write_fragment_exact]
    exact local_cell_store_execution s f m next p q ha hp hq hf hm fits h
  · exact heapStored_cellMemory stored p q h

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.alloc_write_fragment_exact
#print axioms SectorLisp.WasmBridge.alloc_write_fragment_correct
