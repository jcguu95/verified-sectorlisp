import IrisWasm.Rules.IrisRulesResources
import SectorLispWasm.Memory
import SectorLispWasm.Primitives
import SlispCompiler.Wasm.MemoryRepresentation

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Four bytes inserted without changing the memory type; bounds are proved separately. -/
def wordMemory (m : Memory) (a : Nat) (w : I32) : Memory :=
  ⟨MemoryList.ofBytes (m.data.data.take a ++ bits (.int32 w) ++ m.data.data.drop (a+4)), m.type⟩

theorem bits_i32_length (w : I32) : (bits (.int32 w)).length = 4 := by
  simp [bits, serialiseI32, length_encodeInt]

theorem bits_i32_expansion (w : I32) : bits (.int32 w) =
    [BitVec.ofNat 8 w.toNat, BitVec.ofNat 8 (w.toNat / 256),
     BitVec.ofNat 8 (w.toNat / 65536), BitVec.ofNat 8 (w.toNat / 16777216)] := by
  simp only [bits, serialiseI32, encodeInt]
  have hdiv (n : Nat) : (n : Int) / 256 = ((n / 256 : Nat) : Int) := rfl
  simp only [hdiv, BitVec.ofInt_natCast, Nat.div_div_eq_div_mul]

theorem store_word (m : Memory) (a : Nat) (w : I32) (h : a+4 ≤ lengthMem m) :
    store m a 0 (bits (.int32 w)) 4 = some (wordMemory m a w) := by
  rw [IrisWasm.store_eq]
  simp only [Nat.add_zero, ite_eq_left h]
  have hb : bytesTakefill 0 4 (bits (.int32 w)) = bits (.int32 w) := by
    simpa only [bits_i32_length] using bytesTakefill_of_length 0 (bits (.int32 w))
  simp only [hb, wordMemory]

theorem wordMemory_length (m : Memory) (a : Nat) (w : I32) (h : a+4 ≤ lengthMem m) :
    lengthMem (wordMemory m a w) = lengthMem m := by
  simp only [wordMemory, lengthMem, MemoryList.length_ofBytes,
    List.length_append, List.length_take, MemoryList.length_data,
    bits_i32_length, List.length_drop]
  unfold lengthMem at h
  omega

/-- The finite target memory produces the exact byte update used by our heap representation. -/
theorem wordMemory_view (m : Memory) (a : Nat) (w : I32) (h : a+4 ≤ lengthMem m) :
    memoryView (wordMemory m a w).data = store32 (memoryView m.data) a w := by
  funext i
  have ha : a ≤ m.data.data.length := by
    rw [MemoryList.length_data]; unfold lengthMem at h; omega
  simp only [memoryView, ← MemoryList.data_getElem?, wordMemory,
    MemoryList.data_ofBytes, bits_i32_expansion, store32,
    List.getElem?_append, List.length_append, List.length_take,
    List.length_cons, List.length_nil, List.getElem?_take, List.getElem?_drop,
    List.getElem?_cons, List.getElem?_nil, Nat.min_eq_left ha]
  grind

theorem lookup_view (m : MemoryList) (a : Nat) (h : a < m.lengthMem) :
    m.memLookup a = some (memoryView m a) := by
  simp [memoryView, MemoryList.memLookup, h]

/-- No load-result assumption: finite memory bounds construct the four actual bytes. -/
theorem load_word_bytes (m : Memory) (a : Nat) (h : a+4 ≤ lengthMem m) :
    load m a 0 4 = some [memoryView m.data a, memoryView m.data (a+1),
      memoryView m.data (a+2), memoryView m.data (a+3)] := by
  unfold load
  rw [ite_eq_left (by simpa using h)]
  change those [m.data.memLookup a, m.data.memLookup (a+1),
    m.data.memLookup (a+2), m.data.memLookup (a+3)] = _
  unfold lengthMem at h
  rw [lookup_view _ _ (by omega), lookup_view _ _ (by omega),
    lookup_view _ _ (by omega), lookup_view _ _ (by omega)]
  rfl

theorem deserialize_four (b0 b1 b2 b3 : Byte) :
    wasmDeserialise [b0,b1,b2,b3] .i32 = .int32 (BitVec.ofNat 32
      (b0.toNat + 256*b1.toNat + 65536*b2.toNat + 16777216*b3.toNat)) := by
  have he : decodeInt [b0,b1,b2,b3] =
      ((b0.toNat + 256*b1.toNat + 65536*b2.toNat + 16777216*b3.toNat : Nat) : Int) := by
    simp only [decodeInt]
    omega
  simp only [wasmDeserialise, he, BitVec.ofInt_natCast]

/-- An actual i32.load returns precisely our heap's word-level byte representation. -/
theorem load_word_step (s : StoreRecord) (f : Frame) (m : Memory) (a : I32)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (h : a.toNat+4 ≤ lengthMem m) :
    Reduce s f [const32 a, .basic (.load .i32 none ⟨0,2,0⟩)] s f
      [const32 (load32 (memoryView m.data) a.toNat)] := by
  have step := Reduce.loadSuccess (s := s) (f := f) (t := .i32)
    (k := .i32 a) (ma := ⟨0,2,0⟩) 0 m hf hm (load_word_bytes m a.toNat h)
  simpa only [const32, AddressOperand.value, deserialize_four, load32] using step

/-- Actual i32.store produces the proven finite-memory word update. -/
theorem store_word_step (s : StoreRecord) (f : Frame) (m : Memory) (a w : I32)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (h : a.toNat+4 ≤ lengthMem m) :
    Reduce s f [const32 a, const32 w, .basic (.store .i32 none ⟨0,2,0⟩)]
      (updSMem s (updateListAt s.mems 0 (wordMemory m a.toNat w))) f [] := by
  exact Reduce.storeSuccess (v := .int32 w) (t := .i32) (k := .i32 a)
    (ma := ⟨0,2,0⟩) m rfl hf hm (store_word m a.toNat w h)

theorem wordMemory_readback (m : Memory) (a : Nat) (w : I32)
    (h : a+4 ≤ lengthMem m) : load32 (memoryView (wordMemory m a w).data) a = w := by
  rw [wordMemory_view m a w h, load32_store32]

theorem wordMemory_preserves_other (m : Memory) (a b : Nat) (w : I32)
    (h : a+4 ≤ lengthMem m) (hd : b+3 < a ∨ a+3 < b) :
    load32 (memoryView (wordMemory m a w).data) b = load32 (memoryView m.data) b := by
  rw [wordMemory_view m a w h, load32_store32_disjoint w hd]

/-- Offset-bearing loads cover the cdr field's original offset=4 instruction. -/
theorem load_word_step_offset (s : StoreRecord) (f : Frame) (m : Memory) (a : I32) (off : Nat)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (h : a.toNat+off+4 ≤ lengthMem m) :
    Reduce s f [const32 a, .basic (.load .i32 none ⟨0,2,off⟩)] s f
      [const32 (load32 (memoryView m.data) (a.toNat+off))] := by
  have hl : load m a.toNat off 4 = some [memoryView m.data (a.toNat+off),
      memoryView m.data (a.toNat+off+1), memoryView m.data (a.toNat+off+2),
      memoryView m.data (a.toNat+off+3)] := by
    simpa only [load, Nat.add_zero, Nat.add_assoc] using load_word_bytes m (a.toNat+off) h
  have step := Reduce.loadSuccess (s := s) (f := f) (t := .i32)
    (k := .i32 a) (ma := ⟨0,2,off⟩) 0 m hf hm hl
  simpa only [const32, AddressOperand.value, deserialize_four, load32] using step

theorem store_word_step_offset (s : StoreRecord) (f : Frame) (m : Memory) (a w : I32) (off : Nat)
    (hf : f.inst.memory[0]? = some 0) (hm : s.mems[0]? = some m)
    (h : a.toNat+off+4 ≤ lengthMem m) :
    Reduce s f [const32 a, const32 w, .basic (.store .i32 none ⟨0,2,off⟩)]
      (updSMem s (updateListAt s.mems 0 (wordMemory m (a.toNat+off) w))) f [] := by
  have hs : store m a.toNat off (bits (.int32 w)) 4 =
      some (wordMemory m (a.toNat+off) w) := by
    simpa only [store, Nat.add_zero, Nat.add_assoc] using store_word m (a.toNat+off) w h
  exact Reduce.storeSuccess (v := .int32 w) (t := .i32) (k := .i32 a)
    (ma := ⟨0,2,off⟩) m rfl hf hm hs

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.bits_i32_expansion
#print axioms SectorLisp.WasmBridge.store_word
#print axioms SectorLisp.WasmBridge.wordMemory_length

#print axioms SectorLisp.WasmBridge.wordMemory_view

#print axioms SectorLisp.WasmBridge.lookup_view

#print axioms SectorLisp.WasmBridge.load_word_bytes

#print axioms SectorLisp.WasmBridge.deserialize_four

#print axioms SectorLisp.WasmBridge.load_word_step

#print axioms SectorLisp.WasmBridge.store_word_step

#print axioms SectorLisp.WasmBridge.wordMemory_readback

#print axioms SectorLisp.WasmBridge.wordMemory_preserves_other

#print axioms SectorLisp.WasmBridge.bits_i32_length

#print axioms SectorLisp.WasmBridge.load_word_step_offset

#print axioms SectorLisp.WasmBridge.store_word_step_offset
