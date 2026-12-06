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
