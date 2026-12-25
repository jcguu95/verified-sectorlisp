import SectorLispWasm.HostMutationBounds

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- An admitted normal mutation preserves the exact global list and the selected
memory's length. The write itself is retained; full memory equality is not claimed. -/
theorem host_mutation_heap_frame (b : HostBindings) (s next : StoreRecord)
    (m : Memory) (count : Global) (n : I32) (u : HostMutation)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (capacity : cellAddress n.toNat≤lengthMem m)
    (normal : hostMutationOutcome b s u=some (.normal next)) :
    next.globals=s.globals ∧ ∃ written, next.mems[b.memoryAddress]?=some written ∧
      lengthMem written=lengthMem m := by
  have live : u.cell<n.toNat := by
    by_cases outside : u.cell≥n.toNat
    · simp [hostMutationOutcome,countLookup,countValue,outside] at normal
    · omega
  have room := host_live_mutation_room m n.toNat u.cell u.cdr live capacity
  let address := cellAddress u.cell+if u.cdr then 4 else 0
  have actual : updSMem s (updateListAt s.mems b.memoryAddress (wordMemory m address u.value))=next := by
    simpa [hostMutationOutcome,countLookup,countValue,memoryLookup,
      show ¬u.cell≥n.toNat by omega,room,address] using normal
  subst next
  refine ⟨rfl,wordMemory m address u.value,?_,wordMemory_length m address u.value room⟩
  have bound : b.memoryAddress<s.mems.length := by
    by_cases bound : b.memoryAddress<s.mems.length
    · exact bound
    have absent := List.getElem?_eq_none (l := s.mems) (i := b.memoryAddress) (by omega)
    rw [memoryLookup] at absent
    contradiction
  change (updateListAt s.mems b.memoryAddress (wordMemory m address u.value))[b.memoryAddress]?=_
  rw [updateListAt_eq_set _ _ _ bound]
  exact List.getElem?_set_self bound

/-- Every ordered mutation list, including skipped events and arbitrary earlier
successful writes, excludes outside-memory failure while the initial full heap
fits the selected memory. No normal result or future state is assumed. -/
theorem host_mutations_memory_fault_impossible (b : HostBindings) (s out : StoreRecord)
    (m : Memory) (count : Global) (n : I32) (event : Nat) (us : List HostMutation)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (memoryLookup : s.mems[b.memoryAddress]?=some m)
    (capacity : cellAddress n.toNat≤lengthMem m) :
    hostMutationsOutcome b event us s≠some (.failed out .outsideMemory) := by
  induction us generalizing s m with
  | nil => simp [hostMutationsOutcome]
  | cons u us ih =>
    by_cases selected : u.event=event
    · cases single : hostMutationOutcome b s u with
      | none => simp [hostMutationsOutcome,selected,single]
      | some outcome =>
        cases outcome with
        | failed failedStore reason =>
          cases reason with
          | outsideHeap => simp [hostMutationsOutcome,selected,single]
          | outsideMemory =>
            exact False.elim (host_mutation_memory_fault_impossible b s failedStore m count n u
              countLookup countValue memoryLookup capacity single)
        | normal next =>
          obtain ⟨globals,written,lookup,length⟩ := host_mutation_heap_frame b s next m count n u
            countLookup countValue memoryLookup capacity single
          have countNext : next.globals[b.countAddress]?=some count := by rw [globals];exact countLookup
          have capacityNext : cellAddress n.toNat≤lengthMem written := by rw [length];exact capacity
          simpa [hostMutationsOutcome,selected,single] using ih next written countNext lookup capacityNext
    · simpa [hostMutationsOutcome,selected] using ih s m countLookup memoryLookup capacity

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.host_mutation_heap_frame
#print axioms SectorLisp.WasmBridge.host_mutations_memory_fault_impossible
