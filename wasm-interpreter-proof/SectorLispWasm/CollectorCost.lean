import SectorLisp.LogicalGc

namespace SectorLisp.WasmBridge

/-- Source-only native tick accounting for the original logical collector.
Each stopped copy costs one tick; a copied cell adds one copy tick and one allocation
in addition to its two children. BOTH original recursive orders remain represented.
This does not assert that arbitrary mixed-order results equal the car-first Wasm result. -/
inductive LogicalGcCost (src : Heap) (mark : Nat) : Heap → Nat → Ptr → CopyResult → Nat → Prop where
  | atom (h next symbol) : LogicalGcCost src mark h next (.atom symbol) ⟨h,next,.atom symbol⟩ 1
  | old (h next address) : address<mark →
      LogicalGcCost src mark h next (.cell address) ⟨h,next,.cell address⟩ 1
  | carFirst {h next address p q rp rq firstCost secondCost} : mark≤address → src address=some (p,q) →
      LogicalGcCost src mark h next p rp firstCost →
      LogicalGcCost src mark rp.heap rp.next q rq secondCost →
      LogicalGcCost src mark h next (.cell address)
        ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ (2+firstCost+secondCost)
  | cdrFirst {h next address p q rp rq firstCost secondCost} : mark≤address → src address=some (p,q) →
      LogicalGcCost src mark h next q rq secondCost →
      LogicalGcCost src mark rq.heap rq.next p rp firstCost →
      LogicalGcCost src mark h next (.cell address)
        ⟨write rp.heap rp.next (rp.root,rq.root),rp.next+1,.cell rp.next⟩ (2+secondCost+firstCost)

/-- The outer collect body and compaction loop do not call tick6; only the copier
and its allocations contribute ticks. Exact compacted heap/frontier/root are retained. -/
inductive HeapCollectCost (mark : Nat) : Heap → Nat → Ptr → Heap → Nat → Ptr → Nat → Prop where
  | run {src base p r cost} : LogicalGcCost src mark src base p r cost →
      HeapCollectCost mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) cost

theorem logical_gc_cost_exists {src : Heap} {mark next : Nat} {h : Heap} {p : Ptr} {r : CopyResult}
    (source : LogicalGc src mark h next p r) : ∃ cost, LogicalGcCost src mark h next p r cost := by
  induction source with
  | atom h next symbol => exact ⟨1,.atom h next symbol⟩
  | old h next address old => exact ⟨1,.old h next address old⟩
  | carFirst bound found first second ihFirst ihSecond =>
    obtain ⟨a,ha⟩:=ihFirst; obtain ⟨b,hb⟩:=ihSecond
    exact ⟨2+a+b,.carFirst bound found ha hb⟩
  | cdrFirst bound found second first ihSecond ihFirst =>
    obtain ⟨b,hb⟩:=ihSecond; obtain ⟨a,ha⟩:=ihFirst
    exact ⟨2+b+a,.cdrFirst bound found hb ha⟩

theorem logical_gc_cost_erases {src : Heap} {mark next cost : Nat} {h : Heap} {p : Ptr} {r : CopyResult}
    (source : LogicalGcCost src mark h next p r cost) : LogicalGc src mark h next p r := by
  induction source with
  | atom h next symbol => exact .atom h next symbol
  | old h next address old => exact .old h next address old
  | carFirst bound found first second ihFirst ihSecond => exact .carFirst bound found ihFirst ihSecond
  | cdrFirst bound found second first ihSecond ihFirst => exact .cdrFirst bound found ihSecond ihFirst

/-- The finite source certificate determines both allocation growth and exact tick cost. -/
theorem logical_gc_cost_allocation_count {src : Heap} {mark next cost : Nat} {h : Heap} {p : Ptr} {r : CopyResult}
    (source : LogicalGcCost src mark h next p r cost) :
    ∃ copied, r.next=next+copied ∧ cost=1+3*copied := by
  induction source with
  | atom h next symbol => exact ⟨0,rfl,rfl⟩
  | old h next address old => exact ⟨0,rfl,rfl⟩
  | carFirst bound found first second ihFirst ihSecond =>
    obtain ⟨a,nextA,costA⟩:=ihFirst; obtain ⟨b,nextB,costB⟩:=ihSecond
    exact ⟨a+b+1,by dsimp; omega,by omega⟩
  | cdrFirst bound found second first ihSecond ihFirst =>
    obtain ⟨b,nextB,costB⟩:=ihSecond; obtain ⟨a,nextA,costA⟩:=ihFirst
    exact ⟨b+a+1,by dsimp; omega,by omega⟩

theorem heap_collect_cost_exists {src out : Heap} {mark base next : Nat} {p root : Ptr}
    (source : C.HeapCollect mark src base p out next root) :
    ∃ cost, HeapCollectCost mark src base p out next root cost := by
  cases source with
  | run copied => obtain ⟨cost,budget⟩:=logical_gc_cost_exists copied; exact ⟨cost,.run budget⟩

theorem heap_collect_cost_erases {src out : Heap} {mark base next cost : Nat} {p root : Ptr}
    (source : HeapCollectCost mark src base p out next root cost) : C.HeapCollect mark src base p out next root := by
  cases source with
  | run copied => exact .run (logical_gc_cost_erases copied)

/-- Exact tick budget follows from the source compacted frontier, for either original order. -/
theorem heap_collect_cost_ticks {src out : Heap} {mark base next cost : Nat} {p root : Ptr}
    (source : HeapCollectCost mark src base p out next root cost) :
    mark≤next ∧ cost=1+3*(next-mark) := by
  cases source with
  | run copied =>
    obtain ⟨cells,growth,ticks⟩:=logical_gc_cost_allocation_count copied
    constructor <;> omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.logical_gc_cost_exists
#print axioms SectorLisp.WasmBridge.logical_gc_cost_erases
#print axioms SectorLisp.WasmBridge.logical_gc_cost_allocation_count
#print axioms SectorLisp.WasmBridge.heap_collect_cost_exists
#print axioms SectorLisp.WasmBridge.heap_collect_cost_erases
#print axioms SectorLisp.WasmBridge.heap_collect_cost_ticks
