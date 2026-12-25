import SlispCompiler.Correctness.FullImageCallPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Data-field addresses depend on DS/frontier/BX, independently of native CS. -/
theorem fullImageCons_field_addresses {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx = 2) (capacity : next+1 < 8192) :
    (consFirst st).toNat = 64512+4*next ∧ (consSecond st).toNat = 64512+4*next+2 := by
  constructor
  · unfold consFirst
    rw [heap.ds,physical_boot_toNat,heap.frontier,encodeCell_toNat heap.capacity]
    omega
  · unfold consSecond
    rw [heap.ds,physical_boot_toNat,bx,heap.frontier]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide,encodeCell_toNat heap.capacity]
    omega

/-- The four allocation bytes preserve every word preceding the fresh cell. -/
theorem fullImageCons_old_word {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx=2) (capacity : next+1<8192)
    {point : Address} (below : point.toNat+1 < 64512+4*next) :
    read16 (cons6 st).memory point = read16 st.memory point := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses heap bx capacity
  have a : WordApart point (consFirst st) := wordApart_of_lt (by omega) (by omega) (by omega)
  have b : WordApart point (consSecond st) := wordApart_of_lt (by omega) (by omega) (by omega)
  change read16 (cons5 st).memory point = _
  rw [cons5_memory,cons3_memory,read16_frame b.1 b.2.1 b.2.2.1 b.2.2.2,
    read16_frame a.1 a.2.1 a.2.2.1 a.2.2.2]

/-- Heap refinement of the canonical native allocation needs no code-segment
or successful execution premise. Actual events supply this RAM separately. -/
theorem fullImageCons_machineHeap {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx=2) (capacity : next+1<8192)
    {p q : Ptr} (car : st.regs .di=encodePtr p) (cdr : st.regs .ax=encodePtr q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q) :
    MachineHeap (cons6 st) (write h next (p,q)) (next+1) := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses heap bx capacity
  have apart : WordApart (consFirst st) (consSecond st) := wordApart_of_lt (by omega) (by omega) (by omega)
  have fields : MachineCell (cons6 st) (encodeCell next) (encodePtr p) (encodePtr q) := by
    change read16 (cons6 st).memory (physical (st.segments .ds) (encodeCell next)) = encodePtr p ∧
      read16 (cons6 st).memory (physical (st.segments .ds) (encodeCell next+2)) = encodePtr q
    have a : physical (st.segments .ds) (encodeCell next) = consFirst st := by rw [consFirst,heap.frontier]
    have b : physical (st.segments .ds) (encodeCell next+2) = consSecond st := by
      rw [consSecond,bx,heap.frontier,BitVec.add_comm]
    rw [a,b]
    change read16 (cons5 st).memory (consFirst st)=encodePtr p ∧ read16 (cons5 st).memory (consSecond st)=encodePtr q
    rw [cons5_memory,cons3_memory]
    constructor
    · rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at,car]
    · rw [write16_at,cdr]
  refine ⟨heap.ds,capacity,?_,?_,?_,?_⟩
  · rw [cons6_regs,heap.frontier,encodeCell_succ]
  · intro a r s hc
    by_cases same : a=next
    · omega
    · simp only [write,if_neg same] at hc
      have := heap.domain a r s hc
      omega
  · intro a r s hc
    by_cases same : a=next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact ⟨ptrInHeap_mono (by omega) hp,ptrInHeap_mono (by omega) hq⟩
    · simp only [write,if_neg same] at hc
      obtain ⟨hr,hs⟩ := heap.children a r s hc
      exact ⟨ptrInHeap_mono (by omega) hr,ptrInHeap_mono (by omega) hs⟩
  · intro a r s hc
    by_cases same : a=next
    · subst a
      have pair := Option.some.inj ((write_here h next (p,q)).symm.trans hc)
      cases pair
      exact fields
    · simp only [write,if_neg same] at hc
      have old := heap.domain a r s hc
      obtain ⟨hr,hs⟩ := heap.encoded a r s hc
      have frame (d : Nat) (bounded : d≤2) : loadWord (cons6 st) .ds (encodeCell a+BitVec.ofNat 16 d)=loadWord st .ds (encodeCell a+BitVec.ofNat 16 d) := by
        apply fullImageCons_old_word heap bx capacity
        change (physical (st.segments .ds) (encodeCell a+BitVec.ofNat 16 d)).toNat+1 < 64512+4*next
        rw [heap.ds,cellField_toNat (by omega) d bounded]
        omega
      exact ⟨(by simpa using (frame 0 (by decide)).trans (by simpa using hr)),
        (frame 2 (by decide)).trans hs⟩

/-- The fresh machine cell retains the source cons value and sharing under
whole-heap extension, rather than comparing only the encoded result word. -/
theorem fullImageCons_value {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx=2) (capacity : next+1<8192)
    {p q : Ptr} {x y : Value} (car : st.regs .di=encodePtr p) (cdr : st.regs .ax=encodePtr q)
    (hp : PtrInHeap next p) (hq : PtrInHeap next q) (vx : Represents h p x) (vy : Represents h q y) :
    MachineHeap (cons6 st) (write h next (p,q)) (next+1) ∧
    (cons6 st).regs .ax=encodePtr (.cell next) ∧
    Represents (write h next (p,q)) (.cell next) (.cons x y) := by
  have extension := write_extends (machineHeap_fresh heap) (p,q)
  exact ⟨fullImageCons_machineHeap heap bx capacity car cdr hp hq,
    (cons6_regs st .ax).trans heap.frontier,
    .cons (write_here h next (p,q)) (represents_mono extension vx) (represents_mono extension vy)⟩

end SlispCompiler.Correctness
