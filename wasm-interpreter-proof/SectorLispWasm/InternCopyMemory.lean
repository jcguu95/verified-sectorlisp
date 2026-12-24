import SectorLispWasm.InternCopyBytes

namespace SectorLisp.WasmBridge
open Wasm

/-- The exact finite sequence of physical byte writes, with no machine run as an argument. -/
def internCopyMemory (m : Memory) (offset : Nat) : List X86.Byte → Memory
  | [] => m
  | byte::rest => internCopyMemory (byteMemory m offset byte) (offset+1) rest

theorem internMemoryStore_same (s : StoreRecord) (m : Memory) (found : s.mems[0]? = some m) :
    internMemoryStore s m = s := by
  have bound : 0 < s.mems.length := by
    by_cases h : 0 < s.mems.length
    · exact h
    have empty := List.getElem?_eq_none (l := s.mems) (i := 0) (by omega)
    rw [found] at empty; contradiction
  have actual : s.mems[0]=m := by
    simpa only [List.getElem?_eq_getElem bound,Option.some.injEq] using found
  have same : s.mems.set 0 m=s.mems := by rw [←actual]; exact List.set_getElem_self bound
  cases s; simp_all only [internMemoryStore]

theorem TokenStored.head {m : Memory} {scratch : Nat} {byte : X86.Byte} {bytes : List X86.Byte}
    (stored : TokenStored m scratch (byte::bytes)) : memoryView m.data scratch=byte := by
  simpa only [Nat.add_zero] using stored.bytes 0 byte (by simp)

theorem TokenStored.tail {m : Memory} {scratch : Nat} {byte : X86.Byte} {bytes : List X86.Byte}
    (stored : TokenStored m scratch (byte::bytes)) : TokenStored m (scratch+1) bytes := by
  refine ⟨?_,?_⟩
  · intro i b found
    have original := stored.bytes (i+1) b (by simpa using found)
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using original
  · have bound := stored.capacity; simp only [List.length_cons] at bound; omega

/-- A copy destination before scratch cannot change any source token byte. -/
theorem TokenStored.storeBefore {m : Memory} {scratch : Nat} {bytes : List X86.Byte}
    (stored : TokenStored m scratch bytes) (offset : Nat) (byte : X86.Byte)
    (before : offset < scratch) (room : offset+1 ≤ lengthMem m) :
    TokenStored (byteMemory m offset byte) scratch bytes := by
  refine ⟨?_,?_⟩
  · intro i b found
    rw [byteMemory_view m offset byte room]
    have away : scratch+i≠offset := by omega
    simp only [away,ite_false]; exact stored.bytes i b found
  · rw [byteMemory_length m offset byte room]; exact stored.capacity

theorem internCopyMemory_length (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length ≤ lengthMem m) :
    lengthMem (internCopyMemory m offset bytes)=lengthMem m := by
  induction bytes generalizing m offset with
  | nil => rfl
  | cons byte bytes ih =>
    have capacity : offset+1 ≤ lengthMem m := by simp only [List.length_cons] at room; omega
    have length := byteMemory_length m offset byte capacity
    have tailRoom : offset+1+bytes.length ≤ lengthMem (byteMemory m offset byte) := by
      rw [length]; simp only [List.length_cons] at room; omega
    exact (ih _ _ tailRoom).trans length

/-- All bytes outside the exact destination interval survive the complete copy. -/
theorem internCopyMemory_outside (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length ≤ lengthMem m) (index : Nat)
    (outside : index < offset ∨ offset+bytes.length ≤ index) :
    memoryView (internCopyMemory m offset bytes).data index=memoryView m.data index := by
  induction bytes generalizing m offset with
  | nil => rfl
  | cons byte bytes ih =>
    have capacity : offset+1 ≤ lengthMem m := by simp only [List.length_cons] at room; omega
    have tailRoom : offset+1+bytes.length ≤ lengthMem (byteMemory m offset byte) := by
      rw [byteMemory_length _ _ _ capacity]; simp only [List.length_cons] at room; omega
    have tailOutside : index < offset+1 ∨ offset+1+bytes.length ≤ index := by
      simp only [List.length_cons] at outside; omega
    have away : index≠offset := by simp only [List.length_cons] at outside; omega
    rw [internCopyMemory,ih _ _ tailRoom tailOutside,byteMemory_view m offset byte capacity]
    simp only [away,ite_false]

/-- Every copied byte has exactly the original list spelling at its destination. -/
theorem internCopyMemory_bytes (m : Memory) (offset : Nat) (bytes : List X86.Byte)
    (room : offset+bytes.length ≤ lengthMem m) :
    ∀ i byte, bytes[i]? = some byte → memoryView (internCopyMemory m offset bytes).data (offset+i)=byte := by
  induction bytes generalizing m offset with
  | nil => intro i byte found; simp at found
  | cons byte bytes ih =>
    have capacity : offset+1 ≤ lengthMem m := by simp only [List.length_cons] at room; omega
    have tailRoom : offset+1+bytes.length ≤ lengthMem (byteMemory m offset byte) := by
      rw [byteMemory_length _ _ _ capacity]; simp only [List.length_cons] at room; omega
    intro i b found
    cases i with
    | zero =>
      have eq : byte=b := by simpa using found
      simp only [Nat.add_zero,internCopyMemory]
      rw [internCopyMemory_outside _ _ _ tailRoom offset (Or.inl (by omega)),byteMemory_view m offset byte capacity]
      simpa only [ite_true] using eq
    | succ i =>
      have tailFound : bytes[i]? = some b := by simpa using found
      simpa only [internCopyMemory,Nat.add_assoc,Nat.add_comm 1 i,Nat.succ_eq_add_one] using
        ih _ _ tailRoom i b tailFound

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.internMemoryStore_same
#print axioms SectorLisp.WasmBridge.TokenStored.head
#print axioms SectorLisp.WasmBridge.TokenStored.tail
#print axioms SectorLisp.WasmBridge.TokenStored.storeBefore
#print axioms SectorLisp.WasmBridge.internCopyMemory_length
#print axioms SectorLisp.WasmBridge.internCopyMemory_outside
#print axioms SectorLisp.WasmBridge.internCopyMemory_bytes
