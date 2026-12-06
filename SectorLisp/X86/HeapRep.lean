import SectorLisp.GC
import SectorLisp.X86.Cons

namespace SectorLisp.X86

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Upward four-byte cells in the fixed assembly heap, distinct from C offsets. -/
def encodeCell (a : Nat) : Word := BitVec.ofNat 16 (32768 + 4 * a)
def encodePtr : Ptr → Word
  | .atom s => BitVec.ofNat 16 s
  | .cell a => encodeCell a

def PtrInHeap (next : Nat) : Ptr → Prop
  | .atom s => s < 32768
  | .cell a => a < next

theorem encodeCell_toNat {a : Nat} (bound : a < 8192) :
    (encodeCell a).toNat = 32768 + 4 * a := by
  simp [encodeCell, BitVec.toNat_ofNat]
  omega

theorem encodeCell_succ (a : Nat) : encodeCell a + 4 = encodeCell (a + 1) := by
  unfold encodeCell
  change BitVec.ofNat 16 (32768 + 4 * a) + BitVec.ofNat 16 4 = _
  rw [BitVec.ofNat_add_ofNat]
  congr 1

theorem ptrInHeap_mono {n m : Nat} (order : n ≤ m) {p : Ptr}
    (bound : PtrInHeap n p) : PtrInHeap m p := by
  cases p <;> simp only [PtrInHeap] at * <;> omega

/-- The encoding preserves raw EQ identity, including shared cell identities. -/
theorem encodePtr_injective {next : Nat} (capacity : next < 8192) {p q : Ptr}
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (equal : encodePtr p = encodePtr q) : p = q := by
  have words := congrArg BitVec.toNat equal
  cases p with
  | atom s =>
    have hs : s < 32768 := hp
    cases q with
    | atom t =>
      have ht : t < 32768 := hq
      change s % 65536 = t % 65536 at words
      exact congrArg Ptr.atom (by omega)
    | cell a =>
      have ha : a < next := hq
      simp only [encodePtr, BitVec.toNat_ofNat] at words
      rw [encodeCell_toNat (by omega)] at words
      omega
  | cell a =>
    have ha : a < next := hp
    cases q with
    | atom s =>
      have hs : s < 32768 := hq
      simp only [encodePtr, BitVec.toNat_ofNat] at words
      rw [encodeCell_toNat (by omega)] at words
      omega
    | cell b =>
      have hb : b < next := hq
      simp only [encodePtr] at words
      rw [encodeCell_toNat (by omega), encodeCell_toNat (by omega)] at words
      exact congrArg Ptr.cell (by omega)

/-- Unsigned DI < DX is precisely the atom/old-cell stopping test. -/
theorem gc_unsigned_test {next mark : Nat} (capacity : next < 8192) (order : mark ≤ next)
    {p : Ptr} (hp : PtrInHeap next p) :
    (encodePtr p).toNat < (encodeCell mark).toNat ↔ OldPtr mark p := by
  have markBound : mark < 8192 := by omega
  rw [encodeCell_toNat markBound]
  cases p with
  | atom s =>
    simp only [encodePtr, PtrInHeap] at hp ⊢
    simp [OldPtr, BitVec.toNat_ofNat]
    omega
  | cell a =>
    have cellBound : a < 8192 := by change a < next at hp; omega
    simp only [encodePtr, OldPtr]
    rw [encodeCell_toNat cellBound]
    omega

/-- Whole allocated heap representation. Domain and child bounds retain pointer
identity and sharing; unallocated memory bytes remain unconstrained. Symbol string
validity and BIOS behavior are additional obligations, not hidden here. -/
structure MachineHeap (st : State) (h : Heap) (next : Nat) : Prop where
  ds : st.segments .ds = 0x7c0
  capacity : next < 8192
  frontier : st.regs .cx = encodeCell next
  domain : ∀ a p q, h a = some (p, q) → a < next
  children : ∀ a p q, h a = some (p, q) → PtrInHeap next p ∧ PtrInHeap next q
  encoded : ∀ a p q, h a = some (p, q) →
    MachineCell st (encodeCell a) (encodePtr p) (encodePtr q)

theorem machineHeap_fresh {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) : h next = none := by
  cases hc : h next with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p, q⟩
    have impossible := heap.domain next p q hc
    omega

/-- A caller supplies the return stack and code segment, while the heap relation
supplies the actual frontier and allocation-space inequalities. -/
theorem machineHeap_cons_layout {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (room : next + 1 < 8192)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (bx : st.regs .bx = 2) (stackLow : 512 ≤ (st.regs .sp).toNat)
    (stackHigh : (st.regs .sp).toNat + 1 < 32768) : ConsLayout st := by
  have frontier : (st.regs .cx).toNat = 32768 + 4 * next := by
    rw [heap.frontier, encodeCell_toNat heap.capacity]
  exact ⟨cs, heap.ds, ss, bx, by omega, by omega, stackLow, stackHigh⟩

theorem cellField_toNat {a : Nat} (bound : a < 8192) (d : Nat) (field : d ≤ 2) :
    (physical 0x7c0 (encodeCell a + BitVec.ofNat 16 d)).toNat = 64512 + 4 * a + d := by
  rw [physical_boot_toNat]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [encodeCell_toNat bound]
  omega

/-- Both old field words lie strictly before both words of the new allocation. -/
theorem old_field_apart {st : State} (layout : ConsLayout st) {a next : Nat}
    (frontier : st.regs .cx = encodeCell next) (capacity : next < 8192)
    (old : a < next) (d : Nat) (field : d ≤ 2) :
    WordApart (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)) (consFirst st) ∧
    WordApart (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)) (consSecond st) := by
  obtain ⟨first, second, stack⟩ := cons_layout_addresses layout
  have nextNat : (st.regs .cx).toNat = 32768 + 4 * next := by
    rw [frontier, encodeCell_toNat capacity]
  have oldNat : (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)).toNat =
      64512 + 4 * a + d := by
    rw [layout.ds, cellField_toNat (by omega) d field]
  have oldBound : (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)).toNat + 1 < 1048576 := by omega
  exact ⟨wordApart_of_lt oldBound (by omega) (by omega),
    wordApart_of_lt oldBound (by omega) (by omega)⟩

theorem cons_old_field {st : State} (layout : ConsLayout st) {a next : Nat}
    (frontier : st.regs .cx = encodeCell next) (capacity : next < 8192)
    (old : a < next) (d : Nat) (field : d ≤ 2) :
    loadWord (cons6 st) .ds (encodeCell a + BitVec.ofNat 16 d) =
      loadWord st .ds (encodeCell a + BitVec.ofNat 16 d) := by
  obtain ⟨first, second⟩ := old_field_apart layout frontier capacity old d field
  change read16 (cons5 st).memory (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)) = _
  rw [cons5_memory, cons3_memory,
    read16_frame second.1 second.2.1 second.2.2.1 second.2.2.2,
    read16_frame first.1 first.2.1 first.2.2.1 first.2.2.2]
  rfl

/-- The actual four byte writes implement the same heap extension as Lisp alloc. -/
theorem cons_machineHeap {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (layout : ConsLayout st) (room : next + 1 < 8192)
    {p q : Ptr} (car : st.regs .di = encodePtr p) (cdr : st.regs .ax = encodePtr q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q) :
    MachineHeap (cons6 st) (write h next (p, q)) (next + 1) := by
  refine ⟨heap.ds, room, ?_, ?_, ?_, ?_⟩
  · rw [cons6_regs, heap.frontier, encodeCell_succ]
  · intro a r s hc
    by_cases same : a = next
    · omega
    · simp only [write, if_neg same] at hc
      have := heap.domain a r s hc
      omega
  · intro a r s hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p, q)).symm.trans hc)
      cases pair
      exact ⟨ptrInHeap_mono (by omega) hp, ptrInHeap_mono (by omega) hq⟩
    · simp only [write, if_neg same] at hc
      obtain ⟨hr, hs⟩ := heap.children a r s hc
      exact ⟨ptrInHeap_mono (by omega) hr, ptrInHeap_mono (by omega) hs⟩
  · intro a r s hc
    by_cases same : a = next
    · subst a
      have pair := Option.some.inj ((write_here h next (p, q)).symm.trans hc)
      cases pair
      have fields := cons_machine_cell layout
      rw [heap.frontier, car, cdr] at fields
      exact fields
    · simp only [write, if_neg same] at hc
      have old := heap.domain a r s hc
      obtain ⟨first, second⟩ := heap.encoded a r s hc
      change loadWord (cons6 st) .ds (encodeCell a) = encodePtr r ∧
        loadWord (cons6 st) .ds (encodeCell a + 2) = encodePtr s
      have carFrame : loadWord (cons6 st) .ds (encodeCell a) = loadWord st .ds (encodeCell a) := by
        simpa using cons_old_field layout heap.frontier heap.capacity old 0 (by decide)
      have cdrFrame := cons_old_field layout heap.frontier heap.capacity old 2 (by decide)
      simpa using And.intro (carFrame.trans first) (cdrFrame.trans second)

/-- Actual fixed-code execution refines heap allocation and preserves the
represented Lisp value, including all old cells and pointer identities. -/
theorem cons_refines_lisp {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (loaded : CodeLoaded st) (entry : st.ip = 240)
    (layout : ConsLayout st) (room : next + 1 < 8192)
    {p q : Ptr} {x y : Value} (car : st.regs .di = encodePtr p) (cdr : st.regs .ax = encodePtr q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q)
    (vx : Represents h p x) (vy : Represents h q y) :
    Steps 6 st (cons6 st) ∧ MachineHeap (cons6 st) (write h next (p, q)) (next + 1) ∧
    (cons6 st).regs .ax = encodePtr (.cell next) ∧
    Represents (write h next (p, q)) (.cell next) (.cons x y) ∧
    (cons6 st).ip = loadWord st .ss (st.regs .sp) := by
  have extension := write_extends (machineHeap_fresh heap) (p, q)
  exact ⟨cons_steps loaded entry (cons_space_of_layout layout),
    cons_machineHeap heap layout room car cdr hp hq,
    (cons6_regs st .ax).trans heap.frontier,
    .cons (write_here h next (p, q)) (represents_mono extension vx) (represents_mono extension vy),
    cons_return (cons_space_of_layout layout)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.encodeCell_toNat
#print axioms SectorLisp.X86.encodeCell_succ
#print axioms SectorLisp.X86.encodePtr_injective
#print axioms SectorLisp.X86.gc_unsigned_test
#print axioms SectorLisp.X86.machineHeap_fresh
#print axioms SectorLisp.X86.machineHeap_cons_layout
#print axioms SectorLisp.X86.cellField_toNat
#print axioms SectorLisp.X86.old_field_apart
#print axioms SectorLisp.X86.cons_old_field
#print axioms SectorLisp.X86.cons_machineHeap
#print axioms SectorLisp.X86.cons_refines_lisp
