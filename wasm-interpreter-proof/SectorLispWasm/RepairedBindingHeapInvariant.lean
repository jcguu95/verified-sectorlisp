import SectorLispWasm.RepairedReadHeapInvariant
import SectorLispWasm.RepairedPairlisEvaluator

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Every allocated source cell lies below the frontier, and its two children
are live. No liveness of the pointer used to fetch the cell is required. -/
theorem fields_live {h : Heap} {next : Nat} (valid : HeapInvariant h next)
    {address : Nat} {p q : Ptr} (found : h address=some (p,q)) :
    address<next ∧ OldPtr next p ∧ OldPtr next q := by
  have before : address<next := by
    by_cases hn : address<next
    · exact hn
    · have absent:=valid.fresh address (by omega)
      rw [absent] at found
      cases found
  have children:=valid.ordered address p q found
  exact ⟨before,oldPtr_mono (by omega) children.1,oldPtr_mono (by omega) children.2⟩

/-- The original binding fetch has no atomic-field branch. Every successful
fetch therefore obtains live children from allocation history alone. -/
theorem binding_fetch_live {st : Lisp.State} (valid : HeapInvariant st.heap st.next)
    {pointer p q : Ptr} (found : Lisp.fetch st.heap pointer=some (p,q)) :
    OldPtr st.next p ∧ OldPtr st.next q := by
  cases pointer with
  | atom symbol => cases found
  | cell address =>
    have children:=fields_live valid found
    exact ⟨children.2.1,children.2.2⟩

/-- Every original finite association derivation returns a live value and
hence a finite represented tree. No result tree or live environment is assumed. -/
theorem assoc_live {st : Lisp.State} {key environment result : Ptr}
    (source : AssemblyLisp.Assoc st.heap key environment result)
    (valid : HeapInvariant st.heap st.next) : OldPtr st.next result := by
  induction source with
  | hit environmentCell bindingCell => exact (binding_fetch_live valid bindingCell).2
  | miss environmentCell bindingCell different tail ih => exact ih

theorem assoc_represents {st : Lisp.State} {key environment result : Ptr}
    (source : AssemblyLisp.Assoc st.heap key environment result)
    (valid : HeapInvariant st.heap st.next) : ∃ v,Represents st.heap result v :=
  heapInvariant_represents valid (assoc_live source valid)

/-- Original iterative Pairlis allocates the binding before its environment
cell. Both writes preserve the entire heap invariant, old identities and
frontier growth; the returned environment is live. Only the initial environment
must be live. Parameter/argument liveness and post-state shape are not inputs. -/
theorem pairlis_invariant {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result) :
    HeapInvariant st.heap st.next → OldPtr st.next environment →
      HeapInvariant out.heap out.next ∧ OldPtr out.next result ∧
      Extends st.heap out.heap ∧ st.next≤out.next := by
  induction source with
  | nil st arguments environment =>
    intro valid live
    exact ⟨valid,live,extends_refl _,Nat.le_refl _⟩
  | @binding st out parameters arguments environment p ps q qs result hp hq child ih =>
    intro valid live
    have pLive:=(binding_fetch_live valid hp).1
    have qLive:=(binding_fetch_live valid hq).1
    have first : HeapInvariant (Lisp.alloc st p q).heap (Lisp.alloc st p q).next :=
      heapInvariant_write valid pLive qLive
    have pairLive : OldPtr (Lisp.alloc st p q).next (.cell st.next) := by
      change st.next<st.next+1; omega
    have envLive : OldPtr (Lisp.alloc st p q).next environment :=
      oldPtr_mono (by change st.next≤st.next+1; omega) live
    have second : HeapInvariant (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).heap
        (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).next :=
      heapInvariant_write first pairLive envLive
    have extendedLive : OldPtr (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).next
        (.cell (st.next+1)) := by
      change st.next+1<st.next+1+1; omega
    obtain ⟨after,rootLive,extension,order⟩:=ih second extendedLive
    have firstExt:=write_extends (valid.fresh _ (Nat.le_refl _)) (p,q)
    have secondExt:=write_extends (first.fresh _ (Nat.le_refl _)) (.cell st.next,environment)
    refine ⟨after,rootLive,extends_trans (extends_trans firstExt secondExt) extension,?_⟩
    change st.next+1+1≤out.next at order
    omega

/-- Allocation history supplies the resulting finite environment tree. -/
theorem pairlis_represents {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result)
    (valid : HeapInvariant st.heap st.next) (live : OldPtr st.next environment) :
    HeapInvariant out.heap out.next ∧ OldPtr out.next result ∧
    Extends st.heap out.heap ∧ st.next≤out.next ∧ ∃ v,Represents out.heap result v := by
  obtain ⟨after,rootLive,extension,order⟩:=pairlis_invariant source valid live
  exact ⟨after,rootLive,extension,order,heapInvariant_represents after rootLive⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.fields_live
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.binding_fetch_live
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_live
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_represents
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_invariant
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_represents
