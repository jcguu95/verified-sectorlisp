import SectorLisp.X86.ForwardBytes
import SectorLisp.X86.GcStaging

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private theorem word_zero_eq : (BitVec.ofNat 16 0 : Word) = 0 := by decide

/-- Cell/field indices agree with consecutive physical byte offsets. -/
theorem gc_cell_byte_offset {base i : Nat} (bound : base + i < 8192)
    (field : Nat) (fieldBound : field ≤ 2) :
    physical 0x7c0 (encodeCell (base + i) + BitVec.ofNat 16 field) =
      physical 0x7c0 (encodeCell base) + BitVec.ofNat 20 (4 * i + field) := by
  apply BitVec.eq_of_toNat_eq
  rw [cellField_toNat bound field fieldBound]
  have baseBound : base < 8192 := by omega
  have baseAddress : (physical 0x7c0 (encodeCell base)).toNat = 64512 + 4 * base := by
    simpa using cellField_toNat baseBound 0 (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [baseAddress]
  omega

/-- A forward byte move relocates each scratch car/cdr word to its exact
compacted cell offset, preserving the original preadjusted field word. -/
theorem gc_forward_move_field (count : Nat) (memory : Memory) (mark base : Nat)
    (order : mark ≤ base) (capacity : base + count < 8192)
    (i : Nat) (inside : i < count) (field : Nat) (fieldBound : field ≤ 2) :
    read16 (forwardCopyBytes (4 * count) memory
      (physical 0x7c0 (encodeCell mark)) (physical 0x7c0 (encodeCell base)))
      (physical 0x7c0 (encodeCell (mark + i) + BitVec.ofNat 16 field)) =
    read16 memory (physical 0x7c0 (encodeCell (base + i) + BitVec.ofNat 16 field)) := by
  rw [gc_cell_byte_offset (by omega) field fieldBound,
    gc_cell_byte_offset (by omega) field fieldBound]
  apply forwardCopyBytes_word
  · rw [physical_boot_toNat, physical_boot_toNat,
      encodeCell_toNat (by omega), encodeCell_toNat (by omega)]
    omega
  · rw [physical_boot_toNat, encodeCell_toNat (by omega)]
    omega
  · rw [physical_boot_toNat, encodeCell_toNat (by omega)]
    omega
  · omega

/-- The destination starts at mark, so every field word of a cell below mark
survives all stores. This protects old references without assuming a frame. -/
theorem gc_forward_move_old_field (count : Nat) (memory : Memory) (mark base : Nat)
    (order : mark ≤ base) (capacity : base + count < 8192)
    (a : Nat) (old : a < mark) (field : Nat) (fieldBound : field ≤ 2) :
    read16 (forwardCopyBytes (4 * count) memory
      (physical 0x7c0 (encodeCell mark)) (physical 0x7c0 (encodeCell base)))
      (physical 0x7c0 (encodeCell a + BitVec.ofNat 16 field)) =
    read16 memory (physical 0x7c0 (encodeCell a + BitVec.ofNat 16 field)) := by
  let p := physical 0x7c0 (encodeCell a + BitVec.ofNat 16 field)
  have point : p.toNat = 64512 + 4 * a + field :=
    cellField_toNat (by omega) field fieldBound
  have start : (physical 0x7c0 (encodeCell mark)).toNat = 64512 + 4 * mark := by
    simpa using cellField_toNat (by omega) 0 (by decide)
  have nextPoint : (p + 1).toNat = p.toNat + 1 := by
    simp only [BitVec.toNat_add, show (1 : Address).toNat = 1 from by decide]
    omega
  have apart : ∀ i, i < 4 * count →
      p ≠ physical 0x7c0 (encodeCell mark) + BitVec.ofNat 20 i := by
    intro i hi eq
    have number := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at number
    rw [point, start] at number
    omega
  have nextApart : ∀ i, i < 4 * count →
      p + 1 ≠ physical 0x7c0 (encodeCell mark) + BitVec.ofNat 20 i := by
    intro i hi eq
    have number := congrArg BitVec.toNat eq
    rw [nextPoint] at number
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at number
    rw [point, start] at number
    omega
  change read16 (forwardCopyBytes (4 * count) memory
    (physical 0x7c0 (encodeCell mark)) (physical 0x7c0 (encodeCell base))) p = read16 memory p
  unfold read16
  rw [forwardCopyBytes_frame _ _ _ _ apart, forwardCopyBytes_frame _ _ _ _ nextApart]


/-- Exhaustive logical cases of a cell retained by compaction. This only uses
the logical index map; physical byte correspondence is proved separately. -/
theorem compact_heap_cell_cases {h : Heap} {mark base count a : Nat} {p q : Ptr}
    (cell : C.compactHeap h mark base count a = some (p,q)) :
    (a < mark ∧ h a = some (p,q)) ∨
    ∃ i u v, a = mark + i ∧ i < count ∧ h (base + i) = some (u,v) ∧
      p = mapPtr (C.renumber mark base) u ∧ q = mapPtr (C.renumber mark base) v := by
  by_cases old : a < mark
  · exact Or.inl ⟨old, by rw [C.compactHeap_old h mark base count a old] at cell; exact cell⟩
  · by_cases inside : a < mark + count
    · cases source : h (base + (a - mark)) with
      | none => simp [C.compactHeap, old, inside, source] at cell
      | some pair =>
        rcases pair with ⟨u,v⟩
        have fields : (mapPtr (C.renumber mark base) u, mapPtr (C.renumber mark base) v) = (p,q) := by
          simpa [C.compactHeap, old, inside, source, C.mapCell] using cell
        cases fields
        exact Or.inr ⟨a - mark, u, v, by omega, by omega, source, rfl, rfl⟩
    · simp [C.compactHeap, old, inside] at cell

/-- Once the actual forward stores and frontier update have been established,
the staged physical fields represent the compacted logical heap. The premises
are data/segment/register equalities, rather than a machine-heap postcondition.
OldClosed is the explicit semantic obligation for retained old references. -/
theorem machineHeap_of_gc_forward_move {st out : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap st h mark base (base + count)) (closed : OldClosed h mark)
    (ds : out.segments .ds = st.segments .ds)
    (frontier : out.regs .cx = encodeCell (mark + count))
    (memory : out.memory = forwardCopyBytes (4 * count) st.memory
      (physical 0x7c0 (encodeCell mark)) (physical 0x7c0 (encodeCell base))) :
    MachineHeap out (C.compactHeap h mark base count) (mark + count) := by
  have capacity : base + count < 8192 := heap.capacity
  have order : mark ≤ base := heap.order
  refine ⟨ds.trans heap.ds, by omega, frontier, ?_, ?_, ?_⟩
  · intro a p q cell
    rcases compact_heap_cell_cases cell with ⟨old, _⟩ | ⟨i,u,v,idx,inside,_,_,_⟩ <;> omega
  · intro a p q cell
    rcases compact_heap_cell_cases cell with ⟨old, source⟩ | ⟨i,u,v,idx,inside,source,rfl,rfl⟩
    · have children := closed a p q old source
      have bounds := heap.children a p q source
      constructor
      · cases p with
        | atom s => exact bounds.1
        | cell b => change b < mark + count; have oldp : b < mark := children.1; omega
      · cases q with
        | atom s => exact bounds.2
        | cell b => change b < mark + count; have oldq : b < mark := children.2; omega
    · have bounds := heap.children (base + i) u v source
      have allowed := heap.scratchChildren (base + i) u v (by omega) source
      constructor
      · simpa only [Nat.add_sub_cancel_left] using mapped_ptr_bound order heap.lower bounds.1 allowed.1
      · simpa only [Nat.add_sub_cancel_left] using mapped_ptr_bound order heap.lower bounds.2 allowed.2
  · intro a p q cell
    rcases compact_heap_cell_cases cell with ⟨old, source⟩ | ⟨i,u,v,rfl,inside,source,rfl,rfl⟩
    · have fields : MachineCell st (encodeCell a) (encodePtr p) (encodePtr q) := by
        simpa only [if_pos (show a < base by omega)] using heap.encoded a p q source
      constructor
      · change read16 out.memory (physical (out.segments .ds) (encodeCell a)) = _
        rw [ds, heap.ds, memory]
        have moved := gc_forward_move_old_field count st.memory mark base order capacity a old 0 (by decide)
        have original : read16 st.memory (physical 0x7c0 (encodeCell a + BitVec.ofNat 16 0)) = encodePtr p := by
          simpa only [word_zero_eq, BitVec.add_zero, loadWord, heap.ds] using fields.1
        simpa only [word_zero_eq, BitVec.add_zero] using moved.trans original
      · change read16 out.memory (physical (out.segments .ds) (encodeCell a + 2)) = _
        rw [ds, heap.ds, memory]
        have moved := gc_forward_move_old_field count st.memory mark base order capacity a old 2 (by decide)
        have original : read16 st.memory (physical 0x7c0 (encodeCell a + BitVec.ofNat 16 2)) = encodePtr q := by
          simpa only [loadWord, heap.ds] using fields.2
        exact moved.trans original
    · have fields : MachineCell st (encodeCell (base + i)) (encodeGcPtr mark base u) (encodeGcPtr mark base v) := by
        simpa only [if_neg (show ¬ base + i < base by omega)] using heap.encoded (base + i) u v source
      constructor
      · change read16 out.memory (physical (out.segments .ds) (encodeCell (mark + i))) = _
        rw [ds, heap.ds, memory]
        have moved := gc_forward_move_field count st.memory mark base order capacity i inside 0 (by decide)
        have original : read16 st.memory (physical 0x7c0 (encodeCell (base + i) + BitVec.ofNat 16 0)) =
            encodePtr (mapPtr (C.renumber mark base) u) := by
          simpa only [word_zero_eq, BitVec.add_zero, loadWord, heap.ds, encodeGcPtr] using fields.1
        simpa only [word_zero_eq, BitVec.add_zero] using moved.trans original
      · change read16 out.memory (physical (out.segments .ds) (encodeCell (mark + i) + 2)) = _
        rw [ds, heap.ds, memory]
        have moved := gc_forward_move_field count st.memory mark base order capacity i inside 2 (by decide)
        have original : read16 st.memory (physical 0x7c0 (encodeCell (base + i) + BitVec.ofNat 16 2)) =
            encodePtr (mapPtr (C.renumber mark base) v) := by
          simpa only [loadWord, heap.ds, encodeGcPtr] using fields.2
        exact moved.trans original

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_cell_byte_offset
#print axioms SectorLisp.X86.gc_forward_move_field
#print axioms SectorLisp.X86.gc_forward_move_old_field

#print axioms SectorLisp.X86.compact_heap_cell_cases
#print axioms SectorLisp.X86.machineHeap_of_gc_forward_move
