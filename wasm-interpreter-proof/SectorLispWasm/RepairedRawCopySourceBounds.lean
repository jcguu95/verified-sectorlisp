import SectorLispWasm.RepairedRawCollectorInitial
import SectorLispWasm.CollectorCost

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Every finite executable source copy has an exact tick cost and monotone
    allocation frontier. No represented tree, global heap ordering or bound on
    unvisited child pointers is assumed; old roots need not be dereferenced. -/
theorem raw_copy_source_ticks {src heap : Heap} {mark sourceFuel next : Nat}
    {pointer : Ptr} {result : CopyResult}
    (source : copy src mark sourceFuel heap next pointer=some result) :
    next≤result.next ∧ LogicalGcCost src mark heap next pointer result
      (1+3*(result.next-next)) := by
  obtain ⟨cost,costed⟩:=logical_gc_cost_exists (copy_logical_car_first source)
  obtain ⟨copied,frontier,ticks⟩:=logical_gc_cost_allocation_count costed
  have exactTicks : cost=1+3*(result.next-next) := by omega
  exact ⟨by omega,by rwa [←exactTicks]⟩

/-- Only the stopped atom's encoding or the actual newly allocated root is
    needed to bound a finite source result. No whole-heap liveness or root-tree
    representation is assumed. -/
theorem raw_logical_gc_root_valid {src heap : Heap} {mark next : Nat}
    {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result)
    (order : mark≤next) (encoded : Encodable pointer) :
    CopyPtrValid result.next result.root := by
  cases source with
  | atom h next symbol => exact encoded
  | old h next address old => change address<next; omega
  | carFirst bound found first second => change _<_+1; omega
  | cdrFirst bound found second first => change _<_+1; omega

/-- The executable source copier supplies its own root bound. A stopped old
    pointer may be opaque; no source fetch or represented-tree premise is added. -/
theorem raw_copy_source_root_valid {src heap : Heap} {mark sourceFuel next : Nat}
    {pointer : Ptr} {result : CopyResult}
    (source : copy src mark sourceFuel heap next pointer=some result)
    (order : mark≤next) (encoded : Encodable pointer) :
    CopyPtrValid result.next result.root :=
  raw_logical_gc_root_valid (copy_logical_car_first source) order encoded

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_copy_source_ticks
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_logical_gc_root_valid
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_copy_source_root_valid
