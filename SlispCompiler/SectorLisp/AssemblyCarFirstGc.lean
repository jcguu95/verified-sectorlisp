import SectorLisp.AssemblyEval
import SectorLisp.X86.GcLispBoundary

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Pure GC profile of the fixed assembly. The represented tree determines
sufficient depth fuel, and the executable logical copier determines exact
car-before-cdr allocation and relocated pointer identity. This relation
contains no CPU state, machine run/post, RAM bound or BIOS assumption. -/
inductive CarFirstHeapCollect (mark : Nat) : Heap → Nat → Ptr → Heap → Nat → Ptr → Prop where
  | run {src base p tree r} : Represents src p tree →
      copy src mark (tree.depth+1) src base p=some r →
      CarFirstHeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root)

/-- The fixed car-first profile is one permitted existing logical collection.
The original relation remains available; no mixed-order behavior is equated. -/
theorem car_first_heap_collect_erases {mark base next : Nat} {src out : Heap} {p root : Ptr}
    (run : CarFirstHeapCollect mark src base p out next root) : C.HeapCollect mark src base p out next root := by
  cases run with
  | run represented copied => exact C.HeapCollect.run (copy_logical_car_first copied)

/-- Recover the canonical functional GC result from a profile derivation;
this is semantic inversion, not an assumed machine result. -/
theorem car_first_heap_collect_result {mark base next : Nat} {src out : Heap} {p root : Ptr}
    (run : CarFirstHeapCollect mark src base p out next root) :
    ∃ (tree : Value) (r : CopyResult), Represents src p tree ∧
      copy src mark (tree.depth+1) src base p=some r ∧
      out=C.compactHeap r.heap mark base (r.next-base) ∧ next=mark+(r.next-base) ∧
      root=mapPtr (C.renumber mark base) r.root := by
  cases run with
  | run represented copied => exact ⟨_,_,represented,copied,rfl,rfl,rfl⟩

/-- Unlike the mixed-order relation, this profile determines the complete
heap, frontier and encoded pointer identity, including shared inputs. -/
theorem car_first_heap_collect_unique {mark base next firstNext : Nat} {src out firstOut : Heap}
    {p root firstRoot : Ptr}
    (left : CarFirstHeapCollect mark src base p out next root)
    (right : CarFirstHeapCollect mark src base p firstOut firstNext firstRoot) :
    out=firstOut ∧ next=firstNext ∧ root=firstRoot := by
  obtain ⟨tree,r,represented,copied,heapResult,nextResult,rootResult⟩ := car_first_heap_collect_result left
  obtain ⟨firstTree,firstR,firstRepresented,firstCopied,firstHeapResult,firstNextResult,firstRootResult⟩ :=
    car_first_heap_collect_result right
  have treeSame : tree=firstTree := represents_unique represented firstRepresented
  subst firstTree
  have resultSame : r=firstR := Option.some.inj (copied.symm.trans firstCopied)
  subst firstR
  exact ⟨heapResult.trans firstHeapResult.symm,nextResult.trans firstNextResult.symm,
    rootResult.trans firstRootResult.symm⟩

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.car_first_heap_collect_erases
#print axioms SectorLisp.AssemblyLisp.car_first_heap_collect_result
#print axioms SectorLisp.AssemblyLisp.car_first_heap_collect_unique
