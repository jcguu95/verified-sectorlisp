import SectorLisp.AssemblyRead
import SectorLisp.X86.HeapRep

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Reading allocates upward and performs no collection. Old cells keep
pointer identity and exact contents, and the partial atomic view is retained. -/
def ReaderHeapFrame (st out : ReaderState) : Prop :=
  st.eval.data.next ≤ out.eval.data.next ∧
    OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next ∧
    out.eval.atomicFields = st.eval.atomicFields

theorem reader_heap_frame_identity {st out : ReaderState}
    (data : out.eval.data=st.eval.data) (fields : out.eval.atomicFields=st.eval.atomicFields) :
    ReaderHeapFrame st out := by
  refine ⟨?_,?_,fields⟩
  · simpa only [data] using (Nat.le_refl st.eval.data.next)
  · intro address below
    rw [data]

theorem reader_heap_frame_trans {st middle out : ReaderState}
    (first : ReaderHeapFrame st middle) (second : ReaderHeapFrame middle out) :
    ReaderHeapFrame st out := by
  refine ⟨Nat.le_trans first.1 second.1,?_,second.2.2.trans first.2.2⟩
  intro address below
  exact (second.2.1 address (Nat.lt_of_lt_of_le below first.1)).trans (first.2.1 address below)

theorem reader_heap_frame_alloc (st : ReaderState) (head tail : Ptr) :
    ReaderHeapFrame st (allocState st head tail) := by
  refine ⟨by change st.eval.data.next≤st.eval.data.next+1; omega,?_,rfl⟩
  intro address below
  simp [allocState,AssemblyLisp.alloc,Lisp.alloc,write,Nat.ne_of_lt below]

macro "reader_heap_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    exact reader_heap_frame_trans (reader_heap_frame_identity rfl rfl) objectIH
  next =>
    intro st token different nonempty
    exact reader_heap_frame_identity rfl rfl
  next =>
    intro st out value events listRun listIH
    exact listIH
  next =>
    intro st result observed closing
    exact reader_heap_frame_identity rfl rfl
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    exact reader_heap_frame_trans
      (reader_heap_frame_trans (reader_heap_frame_trans (reader_heap_frame_identity rfl rfl) headIH) tailIH)
      (reader_heap_frame_alloc tailState head tail)
))

/-- This frame follows from all finite reader rules, including nested lists;
no old-heap agreement or frontier monotonicity is a semantic premise. -/
theorem read_heap_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : Read context st out value events) :
    ReaderHeapFrame st out := by
  refine Read.rec
    (motive_1 := fun st out value events _ => ReaderHeapFrame st out)
    (motive_2 := fun token st out value events _ => ReaderHeapFrame st out)
    (motive_3 := fun st out value events _ => ReaderHeapFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_heap_branches

theorem read_object_heap_frame {context : ReaderContext} {token : List X86.Byte}
    {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (run : ReadObject context token st out value events) : ReaderHeapFrame st out := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ => ReaderHeapFrame st out)
    (motive_2 := fun token st out value events _ => ReaderHeapFrame st out)
    (motive_3 := fun st out value events _ => ReaderHeapFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_heap_branches

theorem read_list_heap_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadList context st out value events) :
    ReaderHeapFrame st out := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ => ReaderHeapFrame st out)
    (motive_2 := fun token st out value events _ => ReaderHeapFrame st out)
    (motive_3 := fun st out value events _ => ReaderHeapFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_heap_branches

/-- A saved head's represented pointer bound survives reading the whole tail,
including any nested head allocations; it is not re-assumed after recursion. -/
theorem read_list_retained_pointer {context : ReaderContext} {st out : ReaderState}
    {value pointer : Ptr} {events : List X86.BiosEvent}
    (run : ReadList context st out value events)
    (bounded : X86.PtrInHeap st.eval.data.next pointer) :
    X86.PtrInHeap out.eval.data.next pointer :=
  X86.ptrInHeap_mono (read_list_heap_frame run).1 bounded

/-- A previously represented old value survives the entire tail read with the
same pointer. The existing logical heap theorem supplies tree preservation;
reader allocation order alone is not substituted for its closure condition. -/
theorem read_list_retained_value {context : ReaderContext} {st out : ReaderState}
    {value pointer : Ptr} {oldValue : Value} {events : List X86.BiosEvent}
    (run : ReadList context st out value events)
    (closed : OldClosed st.eval.data.heap st.eval.data.next)
    (old : OldPtr st.eval.data.next pointer)
    (represented : Represents st.eval.data.heap pointer oldValue) :
    Represents out.eval.data.heap pointer oldValue :=
  represents_old closed (read_list_heap_frame run).2.1 represented old

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_heap_frame_identity
#print axioms SectorLisp.AssemblyReader.reader_heap_frame_trans
#print axioms SectorLisp.AssemblyReader.reader_heap_frame_alloc
#print axioms SectorLisp.AssemblyReader.read_heap_frame
#print axioms SectorLisp.AssemblyReader.read_object_heap_frame
#print axioms SectorLisp.AssemblyReader.read_list_heap_frame
#print axioms SectorLisp.AssemblyReader.read_list_retained_pointer
#print axioms SectorLisp.AssemblyReader.read_list_retained_value
