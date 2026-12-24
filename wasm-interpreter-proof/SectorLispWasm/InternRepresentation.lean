import SectorLispWasm.InternCreation
import SectorLispWasm.InternSearch

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- A previously terminated name lies strictly before the new allocation. -/
theorem NameStored.createdBefore {m : Memory} {offset : Nat} {name : List X86.Byte}
    (stored : NameStored m offset name) (finish : Nat) (token : List X86.Byte)
    (before : offset+name.length < finish) (room : finish+token.length+1 ≤ lengthMem m) :
    NameStored (internCreatedMemory m finish token) offset name := by
  refine ⟨?_,?_⟩
  · intro i byte found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [internCreatedMemory_outside m finish token room (offset+i) (Or.inl (by omega))]
    exact stored.bytes i byte found
  · rw [internCreatedMemory_outside m finish token room (offset+name.length) (Or.inl before)]
    exact stored.nul

/-- The four physical pointer bytes beyond the new allocation are retained. -/
theorem intern_created_load32_after (m : Memory) (finish : Nat) (token : List X86.Byte)
    (room : finish+token.length+1 ≤ lengthMem m) (address : Nat)
    (afterEnd : finish+token.length+1 ≤ address) :
    load32 (memoryView (internCreatedMemory m finish token).data) address = load32 (memoryView m.data) address := by
  unfold load32
  rw [internCreatedMemory_outside m finish token room address (Or.inr afterEnd),
    internCreatedMemory_outside m finish token room (address+1) (Or.inr (by omega)),
    internCreatedMemory_outside m finish token room (address+2) (Or.inr (by omega)),
    internCreatedMemory_outside m finish token room (address+3) (Or.inr (by omega))]

/-- Creation retains every builtin pointer and old spelling under independent layout bounds. -/
theorem InternNamesStored.created {m : Memory} {start : Nat} {records : List (Nat × List X86.Byte)}
    (stored : InternNamesStored m start records) (finish : Nat) (token : List X86.Byte)
    (before : ∀ (j offset : Nat) (name : List X86.Byte), records[j]? = some (offset,name) → offset+name.length < finish)
    (room : finish+token.length+1 ≤ lengthMem m) (atom : finish+token.length+1 ≤ 32768) :
    InternNamesStored (internCreatedMemory m finish token) start records := by
  refine ⟨?_,?_⟩
  · intro j offset name found
    rw [intern_created_load32_after m finish token room (32768+4*(start+j)) (by omega)]
    exact stored.pointers j offset name found
  · intro j offset name found
    obtain ⟨nameStored,nonzero,bound⟩ := stored.names j offset name found
    exact ⟨nameStored.createdBefore finish token (before j offset name found) room,nonzero,bound⟩

/-- The original ordered dynamic representation gains exactly one final terminated record. -/
theorem InternDynamicStored.appendCreated {m : Memory} {offset finish : Nat}
    {records : List (Nat × List X86.Byte)} (stored : InternDynamicStored m offset finish records)
    (token : List X86.Byte) (nonzero : NoNul token) (room : finish+token.length+1 ≤ lengthMem m)
    (atom : finish+token.length+1 ≤ 32768) :
    InternDynamicStored (internCreatedMemory m finish token) offset (finish+token.length+1)
      (records++[(finish,token)]) := by
  induction stored with
  | nil finish =>
    exact .cons finish (finish+token.length+1) token [] (intern_created_name m finish token room)
      nonzero (by omega) (.nil _)
  | cons offset finish name records nameStored nameNonzero nameAtom tail ih =>
    have lower := tail.lower
    exact .cons offset (finish+token.length+1) name (records++[(finish,token)])
      (nameStored.createdBefore finish token (by omega) room) nameNonzero nameAtom (ih room atom)

/-- Name creation in the atom region retains every represented physical heap cell. -/
theorem intern_created_heap {heap : SectorLisp.Heap} {next : Nat} {m : Memory}
    (stored : HeapStored heap next (memoryView m.data)) (finish : Nat) (token : List X86.Byte)
    (room : finish+token.length+1 ≤ lengthMem m) (atom : finish+token.length+1 ≤ 32768) :
    HeapStored heap next (memoryView (internCreatedMemory m finish token).data) := by
  intro index allocated
  obtain ⟨head,tail,found,car,cdr⟩ := stored index allocated
  refine ⟨head,tail,found,?_,?_⟩
  · rw [intern_created_load32_after m finish token room (cellAddress index) (by simp only [cellAddress]; omega)]
    exact car
  · rw [intern_created_load32_after m finish token room (cellAddress index+4) (by simp only [cellAddress]; omega)]
    exact cdr

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.NameStored.createdBefore
#print axioms SectorLisp.WasmBridge.intern_created_load32_after
#print axioms SectorLisp.WasmBridge.InternNamesStored.created
#print axioms SectorLisp.WasmBridge.InternDynamicStored.appendCreated

#print axioms SectorLisp.WasmBridge.intern_created_heap
