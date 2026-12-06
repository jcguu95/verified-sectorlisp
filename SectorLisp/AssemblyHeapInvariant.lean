import SectorLisp.AssemblyEval
import SectorLisp.LogicalProperties
import SectorLisp.LispBasic

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Logical liveness of the partial atomic view. This is separate from the
16-bit encoding, real atomic byte reads and symbol-name representation. -/
def AtomicHeapLive (st : EvalState) : Prop :=
  ∀ symbol car cdr, st.atomicFields symbol=some (car,cdr) →
    OldPtr st.data.next car ∧ OldPtr st.data.next cdr

/-- Heap validity plus defined atomic child liveness for structural assembly
semantics. This definition does not establish machine or BIOS conformance. -/
def HeapStateValid (st : EvalState) : Prop := Lisp.Valid st.data ∧ AtomicHeapLive st

/-- Assembly lookup has no NIL stop rule; every finite hit/miss derivation
still returns a live pointer when the input environment heap is valid. -/
theorem assembly_assoc_live {heap : Heap} {next : Nat} {key environment result : Ptr}
    (run : Assoc heap key environment result) :
    HeapInvariant heap next → OldPtr next environment → OldPtr next result := by
  induction run with
  | hit environmentCell bindingCell =>
    intro valid live
    have binding := Lisp.fetch_live (st := ⟨heap,next⟩) valid live environmentCell
    exact (Lisp.fetch_live (st := ⟨heap,next⟩) valid binding.1 bindingCell).2
  | miss environmentCell bindingCell different tail ih =>
    intro valid live
    have binding := Lisp.fetch_live (st := ⟨heap,next⟩) valid live environmentCell
    exact ih valid binding.2

/-- The actual assembly Pairlis allocation order preserves validity and every
old heap identity. Its new environment and recursive inputs are derived from
the two allocations, not supplied as desired output invariants. -/
theorem assembly_pairlis_valid {st out : State} {parameters arguments environment result : Ptr}
    (run : Pairlis st parameters arguments environment out result) :
    Lisp.Valid st → OldPtr st.next parameters → OldPtr st.next arguments → OldPtr st.next environment →
      Lisp.Valid out ∧ Lisp.Keeps st out ∧ OldPtr out.next result := by
  induction run with
  | nil st arguments environment =>
    intro valid liveParameters liveArguments liveEnvironment
    exact ⟨valid,Lisp.keeps_refl st,liveEnvironment⟩
  | @binding st out parameters arguments environment p ps q qs result parameterCell argumentCell tail ih =>
    intro valid liveParameters liveArguments liveEnvironment
    have parameterChildren := Lisp.fetch_live valid liveParameters parameterCell
    have argumentChildren := Lisp.fetch_live valid liveArguments argumentCell
    have firstValid := Lisp.alloc_valid valid parameterChildren.1 argumentChildren.1
    have firstFrame := Lisp.alloc_keeps st p q
    have bindingLive : OldPtr (Lisp.alloc st p q).next (.cell st.next) := by
      change st.next < st.next+1
      omega
    have secondValid := Lisp.alloc_valid firstValid bindingLive (oldPtr_mono firstFrame.1 liveEnvironment)
    have prefixFrame := Lisp.keeps_trans firstFrame
      (Lisp.alloc_keeps (Lisp.alloc st p q) (.cell st.next) environment)
    have environmentLive : OldPtr
        (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).next (.cell (st.next+1)) := by
      change st.next+1 < st.next+1+1
      omega
    obtain ⟨outValid,tailFrame,resultLive⟩ := ih secondValid
      (oldPtr_mono prefixFrame.1 parameterChildren.2) (oldPtr_mono prefixFrame.1 argumentChildren.2)
      environmentLive
    exact ⟨outValid,Lisp.keeps_trans prefixFrame tailFrame,resultLive⟩

/-- Heap-aware assembly fetch covers both real cons cells and the explicitly
defined atomic view; liveness is proved from the corresponding invariant. -/
theorem heap_state_fetch_live {st : EvalState} {pointer car cdr : Ptr}
    (valid : HeapStateValid st) (live : OldPtr st.data.next pointer)
    (fields : fetch st pointer=some (car,cdr)) :
    OldPtr st.data.next car ∧ OldPtr st.data.next cdr := by
  cases pointer with
  | atom symbol => exact valid.2 symbol car cdr fields
  | cell address => exact Lisp.fetch_live valid.1 live fields

/-- Assembly alloc updates only data. Existing atomic child liveness grows
monotonically with the frontier, and the new cell is live by construction. -/
theorem heap_state_alloc_valid {st : EvalState} {car cdr : Ptr}
    (valid : HeapStateValid st) (carLive : OldPtr st.data.next car) (cdrLive : OldPtr st.data.next cdr) :
    HeapStateValid (alloc st car cdr) ∧ Lisp.Keeps st.data (alloc st car cdr).data ∧
      OldPtr (alloc st car cdr).data.next (.cell st.data.next) := by
  have dataValid := Lisp.alloc_valid valid.1 carLive cdrLive
  have kept := Lisp.alloc_keeps st.data car cdr
  refine ⟨⟨dataValid,?_⟩,kept,?_⟩
  · intro symbol x y found
    have old := valid.2 symbol x y found
    exact ⟨oldPtr_mono kept.1 old.1,oldPtr_mono kept.1 old.2⟩
  · change st.data.next < st.data.next+1
    omega

/-- Pairlis retains BP/atomic/world state at the semantic layer and extends
the heap. CPU byte/cache/world correspondence remains a separate proof. -/
theorem pairlis_heap_state_valid {st : EvalState} {data : State}
    {parameters arguments environment result : Ptr}
    (run : Pairlis st.data parameters arguments environment data result)
    (valid : HeapStateValid st) (parametersLive : OldPtr st.data.next parameters)
    (argumentsLive : OldPtr st.data.next arguments) (environmentLive : OldPtr st.data.next environment) :
    HeapStateValid {st with data := data} ∧ Lisp.Keeps st.data data ∧ OldPtr data.next result := by
  obtain ⟨dataValid,kept,resultLive⟩ := assembly_pairlis_valid run valid.1 parametersLive argumentsLive environmentLive
  refine ⟨⟨dataValid,?_⟩,kept,resultLive⟩
  intro symbol x y found
  have old := valid.2 symbol x y found
  exact ⟨oldPtr_mono kept.1 old.1,oldPtr_mono kept.1 old.2⟩

/-- The application GC case restores a valid heap, all old input identities
and the represented root value. Atomic fields must refer below the saved mark:
GC does not collect their pointers as additional roots. This matches the
explicit old-child requirement of the actual machine GC tail; it is not
silently inferred from pre-GC frontier liveness. -/
theorem collect_heap_state_valid {input current : EvalState} {root relocated : Ptr}
    {heap : Heap} {next : Nat}
    (valid : HeapStateValid current) (kept : Lisp.Keeps input.data current.data)
    (rootLive : OldPtr current.data.next root)
    (fieldsOld : ∀ symbol car cdr, current.atomicFields symbol=some (car,cdr) →
      OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (run : C.HeapCollect input.data.next current.data.heap current.data.next root heap next relocated) :
    HeapStateValid (collect current heap next) ∧ Lisp.Keeps input.data (collect current heap next).data ∧
      OldPtr next relocated ∧ (∃ value, Represents current.data.heap root value ∧ Represents heap relocated value) := by
  obtain ⟨heapValid,lower,resultLive,agree,tree⟩ := C.heapCollect_valid run valid.1 kept.1 rootLive
  refine ⟨⟨heapValid,?_⟩,⟨lower,?_⟩,resultLive,tree⟩
  · intro symbol car cdr found
    have old := fieldsOld symbol car cdr found
    exact ⟨oldPtr_mono lower old.1,oldPtr_mono lower old.2⟩
  · intro address old
    exact (agree address old).trans (kept.2 address old)

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.assembly_assoc_live
#print axioms SectorLisp.AssemblyLisp.assembly_pairlis_valid
#print axioms SectorLisp.AssemblyLisp.heap_state_fetch_live
#print axioms SectorLisp.AssemblyLisp.heap_state_alloc_valid
#print axioms SectorLisp.AssemblyLisp.pairlis_heap_state_valid
#print axioms SectorLisp.AssemblyLisp.collect_heap_state_valid
