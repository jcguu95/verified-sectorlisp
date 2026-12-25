import SectorLisp.AssemblyEvalInvariant
import SectorLisp.X86.AssemblyRep
import SectorLisp.HeapTreeBounds

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Machine pointer bounds imply logical cell liveness; atoms have a separate
raw-code bound in PtrInHeap that logical OldPtr intentionally omits. -/
theorem ptr_in_heap_old {next : Nat} {pointer : Ptr} (bound : PtrInHeap next pointer) :
    OldPtr next pointer := by
  cases pointer with
  | atom symbol => trivial
  | cell address => exact bound

theorem ptr_in_heap_atoms {next : Nat} {pointer : Ptr} (bound : PtrInHeap next pointer) :
    PtrAtoms 32767 pointer := by
  cases pointer with
  | atom symbol =>
    change symbol < 32768 at bound
    change symbol ≤ 32767
    omega
  | cell address => trivial

/-- Logical liveness alone does not imply the 16-bit atom encoding bound.
The explicit atom bound supplies that missing part. Heap capacity for cells
still belongs to the MachineHeap/collector resource contract. -/
theorem ptr_in_heap_of_old_atoms {next : Nat} {pointer : Ptr}
    (live : OldPtr next pointer) (atoms : PtrAtoms 32767 pointer) : PtrInHeap next pointer := by
  cases pointer with
  | atom symbol =>
    change symbol ≤ 32767 at atoms
    change symbol < 32768
    omega
  | cell address => exact live

/-- Domain bounds derive absence at every index beyond the frontier. They do
not derive allocation of every earlier index or chronological heap edges. -/
theorem machine_heap_fresh_from {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) : FreshFrom heap next := by
  intro address beyond
  cases found : heap address with
  | none => rfl
  | some pair =>
    rcases pair with ⟨car,cdr⟩
    have inside := rep.domain address car cdr found
    omega

/-- The source resource invariant includes both chronology and a filled heap
prefix. MachineHeap itself only bounds the domain and encoded children. -/
theorem machine_heap_logical_valid {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (ordered : HeapOrdered heap) (filled : HeapPrefix heap next) :
    HeapInvariant heap next := ⟨ordered,filled,machine_heap_fresh_from rep⟩

theorem machine_heap_atom_bounds {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) : HeapAtoms 32767 heap := by
  intro address car cdr found
  have children := rep.children address car cdr found
  exact ⟨ptr_in_heap_atoms children.1,ptr_in_heap_atoms children.2⟩

/-- The machine representation supplies partial atomic pointer bounds; the
explicit heap prefix/chronology supplies the structural logical invariant. -/
theorem eval_memory_logical_valid {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (ordered : HeapOrdered semantic.data.heap)
    (filled : HeapPrefix semantic.data.heap semantic.data.next) : AssemblyLisp.HeapStateValid semantic := by
  refine ⟨machine_heap_logical_valid rep.heap ordered filled,?_⟩
  intro symbol car cdr found
  have words := rep.atomic symbol car cdr found
  exact ⟨ptr_in_heap_old words.2.1.1,ptr_in_heap_old words.2.1.2⟩

/-- At the original caller frontier, represented atomic fields supply the
inherited mark premise of the simultaneous structural heap invariant.
Retaining that mark through IO remains an explicit primitive heap obligation. -/
theorem eval_memory_atomic_fields_below {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : AssemblyLisp.AtomicFieldsBelow semantic.data.next semantic := by
  intro symbol car cdr found
  have words := rep.atomic symbol car cdr found
  exact ⟨ptr_in_heap_old words.2.1.1,ptr_in_heap_old words.2.1.2⟩

/-- A represented live input root has a finite bounded-atom tree and a
chronological depth/expansion bound, before any collection executes.
Shared heap DAGs may expand exponentially; this is a sufficient worst case. -/
theorem machine_heap_live_tree_bound {st : State} {heap : Heap} {next : Nat} {pointer : Ptr}
    (rep : MachineHeap st heap next) (ordered : HeapOrdered heap) (filled : HeapPrefix heap next)
    (bound : PtrInHeap next pointer) :
    ∃ value, Represents heap pointer value ∧ ValueAtoms 32767 value ∧
      value.cells < 2^next ∧ value.depth ≤ next := by
  have valid := machine_heap_logical_valid rep ordered filled
  have live := ptr_in_heap_old bound
  obtain ⟨value,tree⟩ := heapInvariant_represents valid live
  have sizes := heap_tree_bounds ordered tree next live
  exact ⟨value,tree,heapAtoms_tree (machine_heap_atom_bounds rep) (ptr_in_heap_atoms bound) tree,sizes.1,sizes.2⟩

/-- Optional conservative frontier-based sufficient GC space/stack bounds.
The full collector may instead use the precise represented value's cells and
depth. This lemma does not replace those less restrictive resource conditions. -/
theorem machine_heap_gc_frontier_sufficient_resources {st : State} {heap : Heap} {next : Nat} {pointer : Ptr}
    (rep : MachineHeap st heap next) (ordered : HeapOrdered heap) (filled : HeapPrefix heap next)
    (bound : PtrInHeap next pointer) (space : next+2^next ≤ 8192)
    (stack : 512+4*(next+1) ≤ (st.regs .sp).toNat) :
    ∃ value, Represents heap pointer value ∧ ValueAtoms 32767 value ∧
      next+value.cells < 8192 ∧ 512+4*(value.depth+1) ≤ (st.regs .sp).toNat := by
  obtain ⟨value,tree,atoms,cells,depth⟩ := machine_heap_live_tree_bound rep ordered filled bound
  exact ⟨value,tree,atoms,by omega,by omega⟩

/-- Combining the retained logical collector invariant and atom-code law
recovers PtrInHeap for its relocated root. Post-collection capacity and the
actual output CPU/memory representation remain separate machine obligations. -/
theorem heap_collect_ptr_in_heap {st : State} {heap output : Heap} {base mark next : Nat}
    {pointer relocated : Ptr} (rep : MachineHeap st heap base)
    (ordered : HeapOrdered heap) (filled : HeapPrefix heap base) (order : mark ≤ base)
    (bound : PtrInHeap base pointer)
    (run : C.HeapCollect mark heap base pointer output next relocated) :
    HeapInvariant output next ∧ mark ≤ next ∧ PtrInHeap next relocated ∧ HeapAtoms 32767 output := by
  obtain ⟨valid,lower,live,agree,tree⟩ := C.heapCollect_valid run
    (machine_heap_logical_valid rep ordered filled) order (ptr_in_heap_old bound)
  obtain ⟨atoms,rootAtoms⟩ := heapCollect_atoms run (machine_heap_atom_bounds rep) (ptr_in_heap_atoms bound)
  exact ⟨valid,lower,ptr_in_heap_of_old_atoms live rootAtoms,atoms⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.ptr_in_heap_old
#print axioms SectorLisp.X86.ptr_in_heap_atoms
#print axioms SectorLisp.X86.ptr_in_heap_of_old_atoms
#print axioms SectorLisp.X86.machine_heap_fresh_from
#print axioms SectorLisp.X86.machine_heap_logical_valid
#print axioms SectorLisp.X86.machine_heap_atom_bounds
#print axioms SectorLisp.X86.eval_memory_logical_valid
#print axioms SectorLisp.X86.eval_memory_atomic_fields_below
#print axioms SectorLisp.X86.machine_heap_live_tree_bound
#print axioms SectorLisp.X86.machine_heap_gc_frontier_sufficient_resources
#print axioms SectorLisp.X86.heap_collect_ptr_in_heap
