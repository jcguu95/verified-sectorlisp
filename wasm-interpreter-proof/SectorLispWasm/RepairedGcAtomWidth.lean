import SectorLispWasm.RepairedReadAtomWidth
import SectorLispWasm.RepairedGcHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

theorem atom_width_map (f : Nat → Nat) {p : Ptr} (width : AtomWidth p) :
    AtomWidth (mapPtr f p) := by cases p <;> exact width

/-- Successful copying preserves all atom payload widths. The input root is
checked only for its atom case; child widths come from the actual source heap. -/
theorem copy_atom_widths {src heap : Heap} {mark fuel next : Nat} {p : Ptr} {out : CopyResult}
    (run : copy src mark fuel heap next p=some out)
    (sourceWidths : HeapAtomWidths src) (heapWidths : HeapAtomWidths heap) (rootWidth : AtomWidth p) :
    HeapAtomWidths out.heap ∧ AtomWidth out.root := by
  induction fuel generalizing heap next p out with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom symbol =>
      simp only [copy,Option.some.injEq] at run
      cases run;exact ⟨heapWidths,rootWidth⟩
    | cell address =>
      by_cases old : address<mark
      · simp only [copy,ite_eq_left old,Option.some.injEq] at run
        cases run;exact ⟨heapWidths,True.intro⟩
      · cases found : src address with
        | none => simp [copy,old,found] at run
        | some cell =>
          rcases cell with ⟨car,cdr⟩
          have children:=sourceWidths address car cdr found
          cases first : copy src mark fuel heap next car with
          | none => simp [copy,old,found,first] at run
          | some rp =>
            cases second : copy src mark fuel rp.heap rp.next cdr with
            | none => simp [copy,old,found,first,second] at run
            | some rq =>
              by_cases ready : rq.heap rq.next=none ∧ mark≤rq.next
              · simp only [copy,ite_eq_right old,found,first,second,ite_eq_left ready,
                  Option.some.injEq] at run
                cases run
                obtain ⟨firstHeap,firstRoot⟩:=ih first heapWidths children.1
                obtain ⟨secondHeap,secondRoot⟩:=ih second firstHeap children.2
                exact ⟨heap_atom_widths_write secondHeap firstRoot secondRoot,True.intro⟩
              · simp [copy,old,found,first,second,ready] at run

/-- Real compaction renumbers cell identities and retains every atom payload. -/
theorem compact_heap_atom_widths {heap : Heap} {mark base count : Nat}
    (widths : HeapAtomWidths heap) : HeapAtomWidths (C.compactHeap heap mark base count) := by
  intro address p q found
  by_cases old : address<mark
  · rw [C.compactHeap_old heap mark base count address old] at found
    exact widths address p q found
  · by_cases bound : address<mark+count
    · cases source : heap (base+(address-mark)) with
      | none => simp [C.compactHeap,old,bound,source] at found
      | some cell =>
        rcases cell with ⟨u,v⟩
        have same : (mapPtr (C.renumber mark base) u,mapPtr (C.renumber mark base) v)=(p,q) := by
          simpa [C.compactHeap,old,bound,source,C.mapCell] using found
        cases same
        have children:=widths _ u v source
        exact ⟨atom_width_map _ children.1,atom_width_map _ children.2⟩
    · simp [C.compactHeap,old,bound] at found

/-- Both permitted recursive orders retain atom widths, including independently
chosen orders at nested cells. This does not equate their cell identities. -/
theorem logical_gc_atom_widths {src heap : Heap} {mark next : Nat} {p : Ptr} {out : CopyResult}
    (source : LogicalGc src mark heap next p out) (sourceWidths : HeapAtomWidths src)
    (heapWidths : HeapAtomWidths heap) (rootWidth : AtomWidth p) :
    HeapAtomWidths out.heap ∧ AtomWidth out.root := by
  induction source with
  | atom => exact ⟨heapWidths,rootWidth⟩
  | old => exact ⟨heapWidths,True.intro⟩
  | @carFirst heap next address p q rp rq new found first second ihFirst ihSecond =>
    have children:=sourceWidths address p q found
    obtain ⟨firstHeap,firstRoot⟩:=ihFirst heapWidths children.1
    obtain ⟨secondHeap,secondRoot⟩:=ihSecond firstHeap children.2
    exact ⟨heap_atom_widths_write secondHeap firstRoot secondRoot,True.intro⟩
  | @cdrFirst heap next address p q rp rq new found first second ihFirst ihSecond =>
    have children:=sourceWidths address p q found
    obtain ⟨firstHeap,firstRoot⟩:=ihFirst heapWidths children.2
    obtain ⟨secondHeap,secondRoot⟩:=ihSecond firstHeap children.1
    exact ⟨heap_atom_widths_write secondHeap secondRoot firstRoot,True.intro⟩

/-- The full mixed-order source collection and real compaction preserve heap
and root atom widths; no car-first restriction or post-state oracle is added. -/
theorem mixed_gc_atom_widths {src out : Heap} {mark base next : Nat} {p root : Ptr}
    (source : C.HeapCollect mark src base p out next root)
    (widths : HeapAtomWidths src) (rootWidth : AtomWidth p) : HeapAtomWidths out ∧ AtomWidth root := by
  cases source with
  | run collected =>
    obtain ⟨heapWidths,resultWidth⟩:=logical_gc_atom_widths collected widths widths rootWidth
    exact ⟨compact_heap_atom_widths heapWidths,atom_width_map _ resultWidth⟩

/-- Every original car-first collection derives the compacted heap/result atom
widths from the real source heap and root, without a post-GC width oracle. -/
theorem gc_atom_widths {src out : Heap} {mark base next : Nat} {p root : Ptr}
    (source : AssemblyLisp.CarFirstHeapCollect mark src base p out next root)
    (widths : HeapAtomWidths src) (rootWidth : AtomWidth p) : HeapAtomWidths out ∧ AtomWidth root := by
  obtain ⟨tree,result,represented,copied,heapEq,nextEq,rootEq⟩:=
    AssemblyLisp.car_first_heap_collect_result source
  obtain ⟨heapWidths,resultWidth⟩:=copy_atom_widths copied widths widths rootWidth
  rw [heapEq,rootEq]
  exact ⟨compact_heap_atom_widths heapWidths,atom_width_map _ resultWidth⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.compact_heap_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.logical_gc_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.mixed_gc_atom_widths
