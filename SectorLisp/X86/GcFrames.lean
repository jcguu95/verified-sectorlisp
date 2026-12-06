import SectorLisp.X86.GcEnter

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The car-call prefix changes only DI and SP among the registers. -/
theorem gc_enter_reg_frame {st : State}
    (test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat)
    (r : Reg) (di : r ≠ .di) (sp : r ≠ .sp) :
    (gcEnter5 st).regs r = st.regs r := by
  have regs := gc_enter2_regs test
  cases r <;> simp_all [gcEnter5, gcEnter4, gcEnter3, execute, setReg, setIp,
    storeWord, setMemory, writeOperand, readOperand]

theorem gc_enter_segment_frame {st : State}
    (test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcEnter5 st).segments = st.segments := gc_enter2_segments test

/-- The decremented call stack pointer is a pure endpoint fact, independent of
any loaded-code premise. The lower bound excludes subtraction wrap. -/
theorem gc_enter_sp {st : State}
    (test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat)
    (lower : 4 ≤ (st.regs .sp).toNat) :
    (gcEnter5 st).regs .sp = st.regs .sp - 4 := by
  have regs2 := gc_enter2_regs test
  have sp4 : (gcEnter4 st).regs .sp = st.regs .sp - 2 := by
    change (gcEnter2 st).regs .sp - 2 = st.regs .sp - 2
    rw [regs2]
  change (gcEnter4 st).regs .sp - 2 = st.regs .sp - 4
  rw [sp4]
  apply BitVec.eq_of_toNat_eq
  have bound : (st.regs .sp).toNat < 65536 := (st.regs .sp).isLt
  simp [BitVec.toNat_sub]
  omega

/-- Distinct two-byte stack words follow from the actual decremented offsets. -/
theorem stack_decrements_apart {st : State} (resources : GcFrameResources st)
    (d e : Nat) (gap : d + 2 ≤ e) (lower : 512 + e ≤ (st.regs .sp).toNat) :
    WordApart (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 d))
      (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 e)) := by
  have dn := word_decrement_toNat (st.regs .sp) d (by omega)
  have en := word_decrement_toNat (st.regs .sp) e (by omega)
  have dh : (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 d)).toNat =
      31744 + ((st.regs .sp).toNat - d) := by
    rw [resources.ss, physical_boot_toNat, dn]
  have eh : (physical (st.segments .ss) (st.regs .sp - BitVec.ofNat 16 e)).toNat =
      31744 + ((st.regs .sp).toNat - e) := by
    rw [resources.ss, physical_boot_toNat, en]
  have upper := resources.upper
  apply wordApart_symm
  apply wordApart_of_lt
  · rw [eh]; omega
  · rw [dh]; omega
  · rw [dh, eh]; omega

/-- Both writes in the prefix are exposed, with values derived from source
fields and the actual CALL next IP. No saved-word correctness is assumed. -/
theorem gc_enter_memory_words {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (entry : st.ip = 304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a = some (p,q)) (inSource : a < base) (newCell : mark ≤ a)
    (root : st.regs .di = encodeCell a) (dx : st.regs .dx = encodeCell mark) :
    (gcEnter5 st).memory =
      write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp - 2)) (encodePtr q))
        (physical (st.segments .ss) (st.regs .sp - 4)) 315 := by
  have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
  have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, dx]
    intro lt
    have old := (gc_unsigned_test baseBound heap.order (p := .cell a) inSource).1 lt
    change a < mark at old
    omega
  have regs2 := gc_enter2_regs test
  have seg2 := gc_enter2_segments test
  have mem2 := gc_enter2_memory test
  have fields : MachineCell st (encodeCell a) (encodePtr p) (encodePtr q) := by
    simpa only [if_pos inSource] using heap.encoded a p q source
  have ea : st.regs .bx + st.regs .di = encodeCell a + 2 := by
    rw [resources.bx, root]
    simp [BitVec.add_comm]
  have cdr2 : loadWord (gcEnter2 st) .ds (encodeCell a + BitVec.ofNat 16 2) = encodePtr q := by
    change read16 (gcEnter2 st).memory (physical ((gcEnter2 st).segments .ds) (encodeCell a + BitVec.ofNat 16 2)) = _
    rw [mem2, seg2]
    simpa [loadWord] using fields.2
  have pushed : (gcEnter3 st).memory =
      write16 st.memory (physical (st.segments .ss) (st.regs .sp - 2)) (encodePtr q) := by
    simp [gcEnter3, execute, readOperand, effectiveOffset, storeWord, setReg, setIp,
      setMemory, regs2, seg2, mem2, ea, cdr2]
  have ip2 : (gcEnter2 st).ip = 308 := by
    rw [gcEnter2_not_taken test]
    change st.ip + 2 + 2 = 308
    rw [entry]; rfl
  have ip4 : (gcEnter4 st).ip = 312 := by
    change (gcEnter2 st).ip + 2 + 2 = 312
    rw [ip2]; rfl
  have sp5 := gc_enter_sp test (by have := resources.lower; omega)
  change (gcEnter4 st).regs .sp - 2 = st.regs .sp - 4 at sp5
  change write16 (gcEnter4 st).memory
    (physical ((gcEnter4 st).segments .ss) ((gcEnter4 st).regs .sp - 2))
    ((gcEnter4 st).ip + 3) = _
  rw [sp5, ip4]
  have memory4 : (gcEnter4 st).memory = (gcEnter3 st).memory := rfl
  have ss4 : (gcEnter4 st).segments .ss = st.segments .ss := congrFun seg2 .ss
  rw [memory4, ss4, pushed]
  rfl

/-- CALL installed the recursive car return address 315; the preceding cdr
save and the caller's own return word survive the two real writes. -/
theorem gc_enter_saved_words {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (entry : st.ip = 304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a = some (p,q)) (inSource : a < base) (newCell : mark ≤ a)
    (root : st.regs .di = encodeCell a) (dx : st.regs .dx = encodeCell mark) :
    loadWord (gcEnter5 st) .ss ((gcEnter5 st).regs .sp) = 315 ∧
    loadWord (gcEnter5 st) .ss (st.regs .sp - 2) = encodePtr q ∧
    loadWord (gcEnter5 st) .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) := by
  have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
  have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, dx]
    intro lt
    have old := (gc_unsigned_test baseBound heap.order (p := .cell a) inSource).1 lt
    change a < mark at old
    omega
  have ss : (gcEnter5 st).segments .ss = st.segments .ss :=
    congrFun (gc_enter_segment_frame test) .ss
  have memory := gc_enter_memory_words heap entry resources source inSource newCell root dx
  have sp := gc_enter_sp test (by have := resources.lower; omega)
  have apart24 : WordApart (physical (st.segments .ss) (st.regs .sp - 2))
      (physical (st.segments .ss) (st.regs .sp - 4)) := by
    simpa using stack_decrements_apart resources 2 4 (by decide) resources.lower
  have apart02 : WordApart (physical (st.segments .ss) (st.regs .sp))
      (physical (st.segments .ss) (st.regs .sp - 2)) := by
    simpa using stack_decrements_apart resources 0 2 (by decide) (by have := resources.lower; omega)
  have apart04 : WordApart (physical (st.segments .ss) (st.regs .sp))
      (physical (st.segments .ss) (st.regs .sp - 4)) := by
    simpa using stack_decrements_apart resources 0 4 (by decide) resources.lower
  change read16 (gcEnter5 st).memory (physical ((gcEnter5 st).segments .ss) ((gcEnter5 st).regs .sp)) = 315 ∧
    read16 (gcEnter5 st).memory (physical ((gcEnter5 st).segments .ss) (st.regs .sp - 2)) = encodePtr q ∧
    read16 (gcEnter5 st).memory (physical ((gcEnter5 st).segments .ss) (st.regs .sp)) = _
  rw [ss, sp, memory]
  refine ⟨write16_at _ _ _, ?_, ?_⟩
  · rw [read16_frame apart24.1 apart24.2.1 apart24.2.2.1 apart24.2.2.2]
    exact write16_at _ _ _
  · rw [read16_frame apart04.1 apart04.2.1 apart04.2.2.1 apart04.2.2.2,
      read16_frame apart02.1 apart02.2.1 apart02.2.2.1 apart02.2.2.2]
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_enter_reg_frame
#print axioms SectorLisp.X86.gc_enter_segment_frame
#print axioms SectorLisp.X86.stack_decrements_apart
#print axioms SectorLisp.X86.gc_enter_memory_words
#print axioms SectorLisp.X86.gc_enter_saved_words

#print axioms SectorLisp.X86.gc_enter_sp
