import SectorLispWasm.CopyMemoryState
import SectorLispWasm.ReadAllocationMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The ACTUAL copier allocation only writes heap bytes at/above65536, and ensure
never shrinks memory. Capacity is derived from the current concrete resource state. -/
theorem copy_allocation_byte_frame {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (room : next<env.limit) (p q : Ptr) :
    ScanPreserves m (cellMemory (ensuredMemory m (allocEnd next)) next p q) 65536 ∧
    lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd next)) next p q) := by
  obtain ⟨old,whole,_⟩:=state.pages
  have bound : cellAddress next+8<4294967296 := by
    have cap:=env.addressBound; unfold cellAddress at cap ⊢; omega
  have capacity : cellAddress next+8≤lengthMem (ensuredMemory m (allocEnd next)) := by
    rw [←allocEnd_toNat next bound]
    exact ensuredMemory_covers m (allocEnd next) old whole
  refine ⟨read_allocation_atom_frame m next p q capacity,?_⟩
  rw [cellMemory_length _ _ _ _ capacity]
  exact ensuredMemory_length_mono m (allocEnd next)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_allocation_byte_frame
