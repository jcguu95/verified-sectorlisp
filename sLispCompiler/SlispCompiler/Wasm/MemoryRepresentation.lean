import SlispCompiler.Wasm.Representation

namespace SlispCompiler.Wasm

/-- A byte-level view used for representation lemmas. Allocation bounds and
actual Wasm load/store transitions must be established by the target semantics;
this function view alone does not provide those transitions. -/
abbrev ByteMemory := Nat → BitVec 8

def load32 (m : ByteMemory) (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((m a).toNat + 256 * (m (a+1)).toNat +
    65536 * (m (a+2)).toNat + 16777216 * (m (a+3)).toNat)

def store32 (m : ByteMemory) (a : Nat) (v : BitVec 32) : ByteMemory :=
  fun i =>
    if i = a then BitVec.ofNat 8 v.toNat
    else if i = a+1 then BitVec.ofNat 8 (v.toNat / 256)
    else if i = a+2 then BitVec.ofNat 8 (v.toNat / 65536)
    else if i = a+3 then BitVec.ofNat 8 (v.toNat / 16777216)
    else m i

theorem store32_outside {m : ByteMemory} {a i : Nat} (v : BitVec 32)
    (outside : i < a ∨ a+3 < i) : store32 m a v i = m i := by
  have h0 : i ≠ a := by omega
  have h1 : i ≠ a+1 := by omega
  have h2 : i ≠ a+2 := by omega
  have h3 : i ≠ a+3 := by omega
  simp [store32, h0, h1, h2, h3]

theorem load32_store32 (m : ByteMemory) (a : Nat) (v : BitVec 32) :
    load32 (store32 m a v) a = v := by
  apply BitVec.eq_of_toNat_eq
  have bound := v.isLt
  simp only [load32, BitVec.toNat_ofNat]
  simp [store32, BitVec.toNat_ofNat]
  omega

theorem load32_store32_disjoint {m : ByteMemory} {a b : Nat} (v : BitVec 32)
    (disjoint : b+3 < a ∨ a+3 < b) :
    load32 (store32 m a v) b = load32 m b := by
  have h0 : b < a ∨ a+3 < b := by omega
  have h1 : b+1 < a ∨ a+3 < b+1 := by omega
  have h2 : b+2 < a ∨ a+3 < b+2 := by omega
  have h3 : b+3 < a ∨ a+3 < b+3 := by omega
  simp only [load32, store32_outside v h0, store32_outside v h1,
    store32_outside v h2, store32_outside v h3]

def storeCell (m : ByteMemory) (a : Nat) (p q : SectorLisp.Ptr) : ByteMemory :=
  store32 (store32 m (cellAddress a) (runtimeWord p))
    (cellAddress a + 4) (runtimeWord q)

theorem load_storeCell_car (m : ByteMemory) (a : Nat) (p q : SectorLisp.Ptr) :
    load32 (storeCell m a p q) (cellAddress a) = runtimeWord p := by
  unfold storeCell
  rw [load32_store32_disjoint (runtimeWord q) (by omega)]
  exact load32_store32 m _ _

theorem load_storeCell_cdr (m : ByteMemory) (a : Nat) (p q : SectorLisp.Ptr) :
    load32 (storeCell m a p q) (cellAddress a + 4) = runtimeWord q :=
  load32_store32 _ _ _

theorem storeCell_outside {m : ByteMemory} {a i : Nat} (p q : SectorLisp.Ptr)
    (outside : i < cellAddress a ∨ cellAddress a+7 < i) :
    storeCell m a p q i = m i := by
  unfold storeCell
  rw [store32_outside (runtimeWord q) (by omega)]
  exact store32_outside (runtimeWord p) (by omega)

/-- Both fields of every other heap cell survive allocation or copying. -/
theorem storeCell_other {m : ByteMemory} {a b : Nat} (p q : SectorLisp.Ptr)
    (different : b ≠ a) :
    load32 (storeCell m a p q) (cellAddress b) = load32 m (cellAddress b) ∧
    load32 (storeCell m a p q) (cellAddress b+4) = load32 m (cellAddress b+4) := by
  have disjoint := cell_fields_disjoint different
  unfold storeCell
  constructor
  · rw [load32_store32_disjoint (runtimeWord q) (by omega),
      load32_store32_disjoint (runtimeWord p) (by omega)]
  · rw [load32_store32_disjoint (runtimeWord q) (by omega),
      load32_store32_disjoint (runtimeWord p) (by omega)]

/-- The typed source heap is represented by the first `next` physical cells.
The target's actual allocated memory capacity is a separate obligation. -/
def HeapStored (h : SectorLisp.Heap) (next : Nat) (m : ByteMemory) : Prop :=
  ∀ a, a < next → ∃ p q, h a = some (p,q) ∧
    load32 m (cellAddress a) = runtimeWord p ∧
    load32 m (cellAddress a+4) = runtimeWord q

theorem heapStored_empty (h : SectorLisp.Heap) (m : ByteMemory) : HeapStored h 0 m := by
  intro a impossible
  omega

theorem heapStored_alloc {h : SectorLisp.Heap} {next : Nat} {m : ByteMemory}
    (stored : HeapStored h next m) (p q : SectorLisp.Ptr) :
    HeapStored (fun a => if a = next then some (p,q) else h a) (next+1)
      (storeCell m next p q) := by
  intro a ha
  by_cases same : a = next
  · subst a
    exact ⟨p,q,by simp,load_storeCell_car m next p q,load_storeCell_cdr m next p q⟩
  · obtain ⟨oldp,oldq,found,hcar,hcdr⟩ := stored a (by omega)
    obtain ⟨carPreserved,cdrPreserved⟩ := storeCell_other p q same
    exact ⟨oldp,oldq,by simp [same,found],carPreserved.trans hcar,cdrPreserved.trans hcdr⟩

theorem heapStored_fetch {h : SectorLisp.Heap} {next a : Nat} {m : ByteMemory}
    {p q : SectorLisp.Ptr} (stored : HeapStored h next m) (allocated : a < next)
    (found : h a = some (p,q)) :
    load32 m (cellAddress a) = runtimeWord p ∧
    load32 m (cellAddress a+4) = runtimeWord q := by
  obtain ⟨oldp,oldq,oldFound,hcar,hcdr⟩ := stored a allocated
  have same : (oldp,oldq) = (p,q) := Option.some.inj (oldFound.symm.trans found)
  cases same
  exact ⟨hcar,hcdr⟩

theorem storeCell_atomic_area {m : ByteMemory} {a i : Nat} (p q : SectorLisp.Ptr)
    (atomic : i < 32768) : storeCell m a p q i = m i := by
  apply storeCell_outside
  left
  simp only [cellAddress]
  omega

end SlispCompiler.Wasm

#print axioms SlispCompiler.Wasm.load32_store32
#print axioms SlispCompiler.Wasm.load_storeCell_car
#print axioms SlispCompiler.Wasm.load_storeCell_cdr
#print axioms SlispCompiler.Wasm.storeCell_other
#print axioms SlispCompiler.Wasm.heapStored_alloc
