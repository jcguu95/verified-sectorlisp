import SectorLisp.AssemblyReadHeap
import SectorLisp.LispBasic

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

macro "reader_valid_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH valid
    exact objectIH valid
  next =>
    intro st token different nonempty valid
    exact ⟨valid,Lisp.keeps_refl _,by trivial⟩
  next =>
    intro st out value events listRun listIH valid
    exact listIH valid
  next =>
    intro st result observed closing valid
    exact ⟨valid,Lisp.keeps_refl _,by trivial⟩
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH valid
    obtain ⟨headValid,headKept,headLive⟩ := headIH valid
    obtain ⟨tailValid,tailKept,tailLive⟩ := tailIH headValid
    refine ⟨Lisp.alloc_valid tailValid (oldPtr_mono tailKept.1 headLive) tailLive,
      Lisp.keeps_trans (Lisp.keeps_trans headKept tailKept) (Lisp.alloc_keeps tailState.eval.data head tail),?_⟩
    change tailState.eval.data.next<tailState.eval.data.next+1
    omega
))

/-- Full finite reader semantics derives heap validity, all old identities,
and live output pointers. Interned atoms require no cons-cell allocation;
list validity follows from the two real child reads and final allocation.
This does not assert the separate15-bit atom range or machine resources. -/
theorem read_heap_invariant {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : Read context st out value events) :
    Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧
      Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value := by
  refine Read.rec
    (motive_1 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_2 := fun token st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_3 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    ?_ ?_ ?_ ?_ ?_ run
  reader_valid_branches

/-- Full finite reader semantics derives heap validity, all old identities,
and live output pointers. Interned atoms require no cons-cell allocation;
list validity follows from the two real child reads and final allocation.
This does not assert the separate15-bit atom range or machine resources. -/
theorem read_object_heap_invariant {context : ReaderContext} {token : List X86.Byte} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadObject context token st out value events) :
    Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧
      Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_2 := fun token st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_3 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    ?_ ?_ ?_ ?_ ?_ run
  reader_valid_branches

/-- Full finite reader semantics derives heap validity, all old identities,
and live output pointers. Interned atoms require no cons-cell allocation;
list validity follows from the two real child reads and final allocation.
This does not assert the separate15-bit atom range or machine resources. -/
theorem read_list_heap_invariant {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadList context st out value events) :
    Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧
      Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_2 := fun token st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    (motive_3 := fun st out value events _ => Lisp.Valid st.eval.data → Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧ OldPtr out.eval.data.next value)
    ?_ ?_ ?_ ?_ ?_ run
  reader_valid_branches

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.read_heap_invariant
#print axioms SectorLisp.AssemblyReader.read_object_heap_invariant
#print axioms SectorLisp.AssemblyReader.read_list_heap_invariant
