import SectorLispWasm.ScanAppend

namespace SectorLisp.WasmBridge
open Wasm

/-- The actual scratch token bytes and readable finite linear-memory extent. No NUL is assumed. -/
structure TokenStored (m : Memory) (scratch : Nat) (token : List X86.Byte) : Prop where
  bytes : ∀ index byte, token[index]? = some byte → memoryView m.data (scratch+index) = byte
  capacity : scratch+token.length ≤ lengthMem m

theorem TokenStored.empty (m : Memory) (scratch : Nat) (room : scratch ≤ lengthMem m) :
    TokenStored m scratch [] := by
  refine ⟨?_,by simpa using room⟩
  intro index byte found
  simp at found

/-- Successful ensure retains old scratch bytes and never decreases physical memory capacity. -/
theorem TokenStored.ensure {m : Memory} {scratch : Nat} {token : List X86.Byte}
    (stored : TokenStored m scratch token) (finish : I32) :
    TokenStored (ensuredMemory m finish) scratch token := by
  refine ⟨?_,?_⟩
  · intro index byte found
    rw [ensuredMemory_view]; exact stored.bytes index byte found
  · have monotone : lengthMem m ≤ lengthMem (ensuredMemory m finish) := by
      unfold ensuredMemory
      split
      · rw [grownMemory_length]; omega
      · exact Nat.le_refl _
    exact Nat.le_trans stored.capacity monotone

/-- The real store8 at the scratch frontier preserves old token bytes and appends exactly one byte. -/
theorem TokenStored.append {m : Memory} {scratch : Nat} {token : List X86.Byte}
    (stored : TokenStored m scratch token) (byte : X86.Byte)
    (room : scratch+token.length+1 ≤ lengthMem m) :
    TokenStored (byteMemory m (scratch+token.length) byte) scratch (token++[byte]) := by
  have view := byteMemory_view m (scratch+token.length) byte room
  refine ⟨?_,?_⟩
  · intro index value found
    rw [view]
    dsimp only
    by_cases before : index < token.length
    · have original : token[index]? = some value := by
        simpa only [List.getElem?_append,before,ite_true] using found
      have different : scratch+index ≠ scratch+token.length := by omega
      rw [if_neg different]; exact stored.bytes index value original
    · have frontier : index=token.length ∧ value=byte := by
        simp only [List.getElem?_append,before,ite_false,List.getElem?_cons,List.getElem?_nil] at found
        split at found
        · rename_i atFrontier
          exact ⟨by omega,by simpa using found.symm⟩
        · contradiction
      rw [frontier.1]; simp only [ite_true,frontier.2]
  · rw [byteMemory_length _ _ _ room,List.length_append,List.length_cons,List.length_nil]
    omega

/-- Extension to the machine word and the actual packed low byte round-trip exactly. -/
theorem extended_byte_low (byte : X86.Byte) : BitVec.ofNat 8 (extendedByte byte).toNat = byte := by
  apply BitVec.eq_of_toNat_eq
  have bound := byte.isLt
  simp only [extendedByte,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show byte.toNat < 4294967296 by omega),Nat.mod_eq_of_lt bound]

/-- Full successful scratch append establishes the original token's appended-byte representation. -/
theorem scratch_append_token (m : Memory) (scratch : Nat) (token : List X86.Byte) (old : X86.Byte)
    (pages : Nat) (stored : TokenStored m scratch token)
    (wholePages : lengthMem m = pages*pageSize)
    (nowrap : scratch+token.length+1+65535 < 4294967296) :
    TokenStored (scratchAppendMemory m (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length) (extendedByte old))
      scratch (token++[old]) := by
  have scratchNat : (BitVec.ofNat 32 scratch).toNat=scratch := Nat.mod_eq_of_lt (by omega)
  have lengthNat : (BitVec.ofNat 32 token.length).toNat=token.length := Nat.mod_eq_of_lt (by omega)
  have bounds := scan_append_address_bounds (BitVec.ofNat 32 scratch) (BitVec.ofNat 32 token.length)
    (by rw [scratchNat,lengthNat]; exact nowrap)
  have finishNat : (BitVec.ofNat 32 scratch+BitVec.ofNat 32 token.length+1).toNat=scratch+token.length+1 := by
    rw [bounds.2.1,scratchNat,lengthNat]
  have room : scratch+token.length+1 ≤
      lengthMem (ensuredMemory m (BitVec.ofNat 32 scratch+BitVec.ofNat 32 token.length+1)) := by
    rw [←finishNat]; exact ensuredMemory_covers m _ pages wholePages
  have address : (BitVec.ofNat 32 scratch+BitVec.ofNat 32 token.length).toNat=scratch+token.length := by
    rw [bounds.1,scratchNat,lengthNat]
  unfold scratchAppendMemory
  rw [address,extended_byte_low]
  exact (stored.ensure _).append old room

/-- Scratch stores outside the physical source heap retain every represented heap field. -/
theorem scratch_append_heap {heap : SectorLisp.Heap} {next : Nat} {m : Memory}
    (scratch : Nat) (token : List X86.Byte) (old : X86.Byte)
    (stored : SlispCompiler.Wasm.HeapStored heap next (memoryView m.data))
    (room : scratch+token.length+1 ≤ lengthMem m)
    (disjoint : ∀ index, index < next →
      SlispCompiler.Wasm.cellAddress index+7 < scratch+token.length ∨
        scratch+token.length < SlispCompiler.Wasm.cellAddress index) :
    SlispCompiler.Wasm.HeapStored heap next
      (memoryView (byteMemory m (scratch+token.length) old).data) := by
  have unchanged (address : Nat)
      (away : address+3 < scratch+token.length ∨ scratch+token.length < address) :
      SlispCompiler.Wasm.load32 (memoryView (byteMemory m (scratch+token.length) old).data) address =
        SlispCompiler.Wasm.load32 (memoryView m.data) address := by
    rw [byteMemory_view m (scratch+token.length) old room]
    have h0 : address ≠ scratch+token.length := by rcases away with h | h <;> omega
    have h1 : address+1 ≠ scratch+token.length := by rcases away with h | h <;> omega
    have h2 : address+2 ≠ scratch+token.length := by rcases away with h | h <;> omega
    have h3 : address+3 ≠ scratch+token.length := by rcases away with h | h <;> omega
    simp only [SlispCompiler.Wasm.load32,h0,h1,h2,h3,ite_false]
  intro index allocated
  obtain ⟨head,tail,found,car,cdr⟩ := stored index allocated
  have away := disjoint index allocated
  refine ⟨head,tail,found,?_,?_⟩
  · rw [unchanged _ (by rcases away with h | h <;> omega)]; exact car
  · rw [unchanged _ (by rcases away with h | h <;> omega)]; exact cdr

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.TokenStored.empty
#print axioms SectorLisp.WasmBridge.TokenStored.ensure
#print axioms SectorLisp.WasmBridge.TokenStored.append
#print axioms SectorLisp.WasmBridge.extended_byte_low
#print axioms SectorLisp.WasmBridge.scratch_append_token
#print axioms SectorLisp.WasmBridge.scratch_append_heap
