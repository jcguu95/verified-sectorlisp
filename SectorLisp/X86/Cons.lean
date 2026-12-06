import SectorLisp.X86.LoadedCode

namespace SectorLisp.X86

/-- These phases are the architectural actions of the six decoded instructions.
The execution theorem separately proves each action is fetched from actual code. -/
def cons1 (st : State) := execute (.xchgReg .di .cx) 2 st
def cons2 (st : State) := execute (.mov (.memory ⟨some .di, none, 0, .ds⟩) (.reg .cx)) 2 (cons1 st)
def cons3 (st : State) := execute (.mov (.memory ⟨some .bx, some .di, 0, .ds⟩) (.reg .ax)) 2 (cons2 st)
def cons4 (st : State) := execute (.lea .cx ⟨some .di, none, 4, .ds⟩) 3 (cons3 st)
def cons5 (st : State) := execute (.xchgReg .ax .di) 1 (cons4 st)
def cons6 (st : State) := execute .ret 1 (cons5 st)

def consFirst (st : State) : Address := physical (st.segments .ds) (st.regs .cx)
def consSecond (st : State) : Address := physical (st.segments .ds) (st.regs .bx + st.regs .cx)
def returnAddress (st : State) : Address := physical (st.segments .ss) (st.regs .sp)

def WordApart (p a : Address) : Prop := p ≠ a ∧ p ≠ a + 1 ∧ p + 1 ≠ a ∧ p + 1 ≠ a + 1

/-- Input byte intervals: the two output words are separate from each other,
loaded code, and the two-byte return address. No per-step safety is assumed. -/
structure ConsSpace (st : State) : Prop where
  codeFirst : ∀ i : Nat, i < 512 →
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ consFirst st ∧
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ consFirst st + 1
  codeSecond : ∀ i : Nat, i < 512 →
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ consSecond st ∧
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ consSecond st + 1
  stackFirst : WordApart (returnAddress st) (consFirst st)
  stackSecond : WordApart (returnAddress st) (consSecond st)
  fields : WordApart (consFirst st) (consSecond st)

macro "x86_cons_simp" : tactic => `(tactic| simp [cons1, cons2, cons3, cons4, cons5, cons6,
  execute, setReg, setIp, storeWord, setMemory, readOperand, writeOperand, effectiveOffset,
  consFirst, consSecond, BitVec.add_assoc])

theorem cons2_memory (st : State) : (cons2 st).memory =
    write16 st.memory (consFirst st) (st.regs .di) := by x86_cons_simp

theorem cons3_memory (st : State) : (cons3 st).memory =
    write16 (write16 st.memory (consFirst st) (st.regs .di)) (consSecond st) (st.regs .ax) := by
  x86_cons_simp

theorem cons5_memory (st : State) : (cons5 st).memory = (cons3 st).memory := rfl

theorem cons5_regs (st : State) (r : Reg) : (cons5 st).regs r =
    match r with
    | .ax => st.regs .cx
    | .cx => st.regs .cx + 4
    | .di => st.regs .ax
    | _ => st.regs r := by
  cases r <;> x86_cons_simp

theorem cons6_regs (st : State) (r : Reg) : (cons6 st).regs r =
    match r with
    | .ax => st.regs .cx
    | .cx => st.regs .cx + 4
    | .di => st.regs .ax
    | .sp => st.regs .sp + 2
    | _ => st.regs r := by
  cases r <;> x86_cons_simp

theorem cons_loaded {st : State} (loaded : CodeLoaded st) (space : ConsSpace st) :
    CodeLoaded (cons1 st) ∧ CodeLoaded (cons2 st) ∧ CodeLoaded (cons3 st) ∧
      CodeLoaded (cons4 st) ∧ CodeLoaded (cons5 st) ∧ CodeLoaded (cons6 st) := by
  have first : CodeLoaded (cons1 st) := loaded
  have second : CodeLoaded (cons2 st) := by
    intro i hi
    change ((cons2 st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
    rw [cons2_memory, write16_frame (space.codeFirst i hi).1 (space.codeFirst i hi).2]
    exact loaded i hi
  have third : CodeLoaded (cons3 st) := by
    intro i hi
    change ((cons3 st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
    rw [cons3_memory, write16_frame (space.codeSecond i hi).1 (space.codeSecond i hi).2,
      write16_frame (space.codeFirst i hi).1 (space.codeFirst i hi).2]
    exact loaded i hi
  exact ⟨first, second, third, third, third, third⟩

/-- The actual loaded machine code takes six CPU steps, including RET. All
later instruction bytes follow from initial code separation and real stores. -/
theorem cons_steps {st : State} (loaded : CodeLoaded st) (ip : st.ip = 240)
    (space : ConsSpace st) : Steps 6 st (cons6 st) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cons_loaded loaded space
  have ip1 : (cons1 st).ip = 242 := by x86_cons_simp; rw [ip]; rfl
  have ip2 : (cons2 st).ip = 244 := by x86_cons_simp; rw [ip]; rfl
  have ip3 : (cons3 st).ip = 246 := by x86_cons_simp; rw [ip]; rfl
  have ip4 : (cons4 st).ip = 249 := by x86_cons_simp; rw [ip]; rfl
  have ip5 : (cons5 st).ip = 250 := by x86_cons_simp; rw [ip]; rfl
  have s0 := step_loaded loaded 240 ip (by decide) cons_window_0
  have s1 := step_loaded l1 242 ip1 (by decide) cons_window_1
  have s2 := step_loaded l2 244 ip2 (by decide) cons_window_2
  have s3 := step_loaded l3 246 ip3 (by decide) cons_window_3
  have s4 := step_loaded l4 249 ip4 (by decide) cons_window_4
  have s5 := step_loaded l5 250 ip5 (by decide) cons_window_5
  exact .succ s0 (.succ s1 (.succ s2 (.succ s3 (.succ s4 (.succ s5 (.zero _))))))

theorem cons_return {st : State} (space : ConsSpace st) :
    (cons6 st).ip = loadWord st .ss (st.regs .sp) := by
  change read16 (cons5 st).memory (physical (st.segments .ss) ((cons5 st).regs .sp)) =
    loadWord st .ss (st.regs .sp)
  rw [cons5_regs, cons5_memory, cons3_memory]
  change read16 (write16 (write16 st.memory (consFirst st) (st.regs .di))
    (consSecond st) (st.regs .ax)) (returnAddress st) = read16 st.memory (returnAddress st)
  rw [read16_frame space.stackSecond.1 space.stackSecond.2.1 space.stackSecond.2.2.1 space.stackSecond.2.2.2,
    read16_frame space.stackFirst.1 space.stackFirst.2.1 space.stackFirst.2.2.1 space.stackFirst.2.2.2]

theorem cons_fields {st : State} (space : ConsSpace st) :
    read16 (cons6 st).memory (consFirst st) = st.regs .di ∧
      read16 (cons6 st).memory (consSecond st) = st.regs .ax := by
  change read16 (cons5 st).memory (consFirst st) = st.regs .di ∧
    read16 (cons5 st).memory (consSecond st) = st.regs .ax
  rw [cons5_memory, cons3_memory]
  constructor
  · rw [read16_frame space.fields.1 space.fields.2.1 space.fields.2.2.1 space.fields.2.2.2]
    exact write16_at _ _ _
  · exact write16_at _ _ _

theorem cons_flags {st : State} (loaded : CodeLoaded st) (ip : st.ip = 240) (space : ConsSpace st) :
    (cons6 st).flags = st.flags := steps_flags (cons_steps loaded ip space)

/-- The concrete procedure precondition uses the boot segment and its two
separate offset ranges. The strict frontier bound leaves the next CX representable. -/
structure ConsLayout (st : State) : Prop where
  cs : st.segments .cs = 0x7c0
  ds : st.segments .ds = 0x7c0
  ss : st.segments .ss = 0x7c0
  bx : st.regs .bx = 2
  heapLower : 32768 ≤ (st.regs .cx).toNat
  heapUpper : (st.regs .cx).toNat + 4 < 65536
  stackLower : 512 ≤ (st.regs .sp).toNat
  stackUpper : (st.regs .sp).toNat + 1 < 32768

theorem address_next_toNat {a : Address} (bound : a.toNat + 1 < 1048576) :
    (a + 1).toNat = a.toNat + 1 := by
  simp [BitVec.toNat_add]
  omega

theorem address_ne_of_toNat_ne {a b : Address} (different : a.toNat ≠ b.toNat) : a ≠ b := by
  intro equal
  exact different (congrArg BitVec.toNat equal)

theorem wordApart_of_lt {a b : Address}
    (aBound : a.toNat + 1 < 1048576) (bBound : b.toNat + 1 < 1048576)
    (apart : a.toNat + 1 < b.toNat) : WordApart a b := by
  have an := address_next_toNat aBound
  have bn := address_next_toNat bBound
  refine ⟨address_ne_of_toNat_ne ?_, address_ne_of_toNat_ne ?_,
    address_ne_of_toNat_ne ?_, address_ne_of_toNat_ne ?_⟩ <;> omega

theorem cons_layout_addresses {st : State} (layout : ConsLayout st) :
    (consFirst st).toNat = 31744 + (st.regs .cx).toNat ∧
    (consSecond st).toNat = 31744 + (st.regs .cx).toNat + 2 ∧
    (returnAddress st).toNat = 31744 + (st.regs .sp).toNat := by
  constructor
  · unfold consFirst
    rw [layout.ds, physical_boot_toNat]
  constructor
  · unfold consSecond
    rw [layout.ds, layout.bx, physical_boot_toNat]
    simp [BitVec.toNat_add]
    have bound := layout.heapUpper
    omega
  · unfold returnAddress
    rw [layout.ss, physical_boot_toNat]

/-- Code/stack/field separation is a consequence of the concrete offset bounds. -/
theorem cons_space_of_layout {st : State} (layout : ConsLayout st) : ConsSpace st := by
  obtain ⟨first, second, stack⟩ := cons_layout_addresses layout
  have heapLow := layout.heapLower
  have heapHigh := layout.heapUpper
  have stackLow := layout.stackLower
  have stackHigh := layout.stackUpper
  have fb : (consFirst st).toNat + 1 < 1048576 := by omega
  have sb : (consSecond st).toNat + 1 < 1048576 := by omega
  have rb : (returnAddress st).toNat + 1 < 1048576 := by omega
  have fn := address_next_toNat fb
  have sn := address_next_toNat sb
  refine ⟨?_, ?_, wordApart_of_lt rb fb (by omega), wordApart_of_lt rb sb (by omega),
    wordApart_of_lt fb sb (by omega)⟩
  · intro i hi
    have code : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744 + i := by
      rw [layout.cs, physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact ⟨address_ne_of_toNat_ne (by omega), address_ne_of_toNat_ne (by omega)⟩
  · intro i hi
    have code : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744 + i := by
      rw [layout.cs, physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact ⟨address_ne_of_toNat_ne (by omega), address_ne_of_toNat_ne (by omega)⟩

theorem cons_frame {st : State} {p : Address}
    (first : p ≠ consFirst st) (firstNext : p ≠ consFirst st + 1)
    (second : p ≠ consSecond st) (secondNext : p ≠ consSecond st + 1) :
    (cons6 st).memory p = st.memory p := by
  change (cons5 st).memory p = st.memory p
  rw [cons5_memory, cons3_memory, write16_frame second secondNext,
    write16_frame first firstNext]

/-- A four-byte cell in actual segmented byte memory. Its fields contain encoded
words; interpreting those words as Lisp objects is the representation relation. -/
def MachineCell (st : State) (pointer car cdr : Word) : Prop :=
  loadWord st .ds pointer = car ∧ loadWord st .ds (pointer + 2) = cdr

theorem cons_machine_cell {st : State} (layout : ConsLayout st) :
    MachineCell (cons6 st) (st.regs .cx) (st.regs .di) (st.regs .ax) := by
  have fields := cons_fields (cons_space_of_layout layout)
  change read16 (cons6 st).memory (physical (st.segments .ds) (st.regs .cx)) = st.regs .di ∧
    read16 (cons6 st).memory (physical (st.segments .ds) (st.regs .cx + 2)) = st.regs .ax
  simpa [consFirst, consSecond, layout.bx, BitVec.add_comm] using fields

theorem cons_frontier {st : State} (layout : ConsLayout st) :
    ((cons6 st).regs .cx).toNat = (st.regs .cx).toNat + 4 := by
  rw [cons6_regs]
  simp [BitVec.toNat_add]
  have bound := layout.heapUpper
  omega

/-- Conditional execution of the pinned binary, with safety derived from initial
resource bounds. This is a procedure theorem, not a complete GC/evaluator result. -/
theorem cons_machine {st : State} (loaded : CodeLoaded st) (entry : st.ip = 240)
    (layout : ConsLayout st) :
    Steps 6 st (cons6 st) ∧ CodeLoaded (cons6 st) ∧
    MachineCell (cons6 st) (st.regs .cx) (st.regs .di) (st.regs .ax) ∧
    (cons6 st).regs .ax = st.regs .cx ∧
    ((cons6 st).regs .cx).toNat = (st.regs .cx).toNat + 4 ∧
    (cons6 st).regs .sp = st.regs .sp + 2 ∧
    (cons6 st).ip = loadWord st .ss (st.regs .sp) ∧
    (cons6 st).flags = st.flags := by
  have space := cons_space_of_layout layout
  have run := cons_steps loaded entry space
  exact ⟨run, (cons_loaded loaded space).2.2.2.2.2,
    cons_machine_cell layout, cons6_regs st .ax, cons_frontier layout,
    cons6_regs st .sp, cons_return space, steps_flags run⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.cons2_memory
#print axioms SectorLisp.X86.cons3_memory
#print axioms SectorLisp.X86.cons5_regs
#print axioms SectorLisp.X86.cons6_regs
#print axioms SectorLisp.X86.cons_loaded
#print axioms SectorLisp.X86.cons_steps
#print axioms SectorLisp.X86.cons_return
#print axioms SectorLisp.X86.cons_fields
#print axioms SectorLisp.X86.cons_flags

#print axioms SectorLisp.X86.address_next_toNat
#print axioms SectorLisp.X86.wordApart_of_lt
#print axioms SectorLisp.X86.cons_layout_addresses
#print axioms SectorLisp.X86.cons_space_of_layout
#print axioms SectorLisp.X86.cons_frame
#print axioms SectorLisp.X86.cons_machine_cell
#print axioms SectorLisp.X86.cons_frontier
#print axioms SectorLisp.X86.cons_machine
