import SectorLispWasm.HostFaultModel

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- A represented live heap contains both four-byte fields of every live cell.
The capacity premise covers the entire heap, not merely the first write. -/
theorem host_live_mutation_room (m : Memory) (n cell : Nat) (cdr : Bool)
    (live : cell<n) (capacity : cellAddress n≤lengthMem m) :
    (cellAddress cell+if cdr then 4 else 0)+4≤lengthMem m := by
  unfold cellAddress at capacity ⊢
  cases cdr <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- Under the concrete count lookup and full heap-capacity invariant, a
single admitted mutation cannot fail the memory guard. Outside-heap rejection
still occurs before that guard. This does not assume mutation success. -/
theorem host_mutation_memory_fault_impossible (b : HostBindings) (s out : StoreRecord)
    (m : Memory) (count : Global) (n : I32) (u : HostMutation)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (capacity : cellAddress n.toNat≤lengthMem m) :
    hostMutationOutcome b s u≠some (.failed out .outsideMemory) := by
  by_cases outside : u.cell≥n.toNat
  · simp [hostMutationOutcome,countLookup,countValue,outside]
  · have room := host_live_mutation_room m n.toNat u.cell u.cdr (by omega) capacity
    simp [hostMutationOutcome,countLookup,countValue,memoryLookup,outside,room]

/-- A count bounded by an accepted heap limit has the same signed and unsigned
integer value. Full host integration must establish this bound from its actual
interpreter state; this arithmetic theorem is not JavaScript syntax semantics. -/
theorem bounded_heap_count_signed_value (n : I32) (limit : Nat)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000) : n.toInt=(n.toNat : Int) := by
  apply BitVec.toInt_eq_toNat_of_lt
  change 2*n.toNat<4294967296
  omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.host_live_mutation_room
#print axioms SectorLisp.WasmBridge.host_mutation_memory_fault_impossible
#print axioms SectorLisp.WasmBridge.bounded_heap_count_signed_value
