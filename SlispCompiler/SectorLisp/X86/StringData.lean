import SectorLisp.X86.Core

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The direction flag selects the actual modular offset adjustment. Bounds
on operands belong to procedure contracts; source/destination segment choices
remain explicit in each data action. No instruction advances IP here. -/
def stringDelta (st : State) (width : Nat) : Word :=
  if st.flags.direction then -BitVec.ofNat 16 width else BitVec.ofNat 16 width

def lodswData (st : State) : State :=
  setReg (setReg st .ax (loadWord st .ds (st.regs .si)))
    .si (st.regs .si+stringDelta st 2)

def lodsbData (st : State) : State :=
  setReg (writeByteReg st .al
    (st.memory (physical (st.segments .ds) (st.regs .si))))
    .si (st.regs .si+stringDelta st 1)

def stosbData (st : State) : State :=
  setReg (setMemory st (storeByte st.memory
    (physical (st.segments .es) (st.regs .di)) (readByteReg st .al)))
    .di (st.regs .di+stringDelta st 1)

/-- SCAS compares the accumulator with ES:DI and retains the accumulator and
memory. Its six status flags are those of the corresponding subtraction. -/
def scaswData (st : State) : State :=
  setFlags (setReg st .di (st.regs .di+stringDelta st 2))
    (aluFlags .cmp (st.regs .ax) (loadWord st .es (st.regs .di)) st.flags)

def scasbData (st : State) : State :=
  setFlags (setReg st .di (st.regs .di+stringDelta st 1))
    (byteAluFlags .cmp (readByteReg st .al)
      (st.memory (physical (st.segments .es) (st.regs .di))) st.flags)

/-- CMPS subtracts ES:DI from DS:SI, updates both indices, and changes no
operand byte. Neither source name nor assembler operand order selects a
different segment or comparison direction. -/
def cmpsbData (st : State) : State :=
  let left := st.memory (physical (st.segments .ds) (st.regs .si))
  let right := st.memory (physical (st.segments .es) (st.regs .di))
  setFlags (setReg (setReg st .si (st.regs .si+stringDelta st 1))
    .di (st.regs .di+stringDelta st 1))
    (byteAluFlags .cmp left right st.flags)

/-- REPE performs its first comparison whenever CX is nonzero, regardless of
the incoming ZF. Each comparison decrements CX; only the new ZF can stop the
next repetition. This is an uninterrupted data action, like REP MOVSB. -/
def repeCmpsbLoop : Nat → State → State
  | 0,st => st
  | count+1,st =>
    let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
    if compared.flags.zero then repeCmpsbLoop count compared else compared

def repeCmpsbData (st : State) : State := repeCmpsbLoop (st.regs .cx).toNat st

theorem lodswData_registers (st : State) (reg : Reg) :
    (lodswData st).regs reg = match reg with
      | .ax => loadWord st .ds (st.regs .si)
      | .si => st.regs .si+stringDelta st 2
      | _ => st.regs reg := by
  cases reg <;> rfl

/-- LODSW must preserve CMP's ZF across the builtin CONS/EQ dispatch path. -/
theorem lodswData_flags (st : State) : (lodswData st).flags = st.flags := rfl

theorem lodsbData_value (st : State) :
    readByteReg (lodsbData st) .al =
      st.memory (physical (st.segments .ds) (st.regs .si)) := by
  change readByteReg (writeByteReg st .al
    (st.memory (physical (st.segments .ds) (st.regs .si)))) .al = _
  exact readByteReg_write_same _ _ _

theorem lodsbData_flags (st : State) : (lodsbData st).flags = st.flags := rfl

theorem stosbData_frame (st : State) {p : Address}
    (apart : p ≠ physical (st.segments .es) (st.regs .di)) :
    (stosbData st).memory p = st.memory p := by
  simp only [stosbData,setReg,setMemory,storeByte,if_neg apart]

theorem scaswData_registers (st : State) (reg : Reg) :
    (scaswData st).regs reg =
      if reg = .di then st.regs .di+stringDelta st 2 else st.regs reg := rfl

theorem scaswData_memory (st : State) : (scaswData st).memory = st.memory := rfl

theorem scaswData_control_flags (st : State) :
    (scaswData st).flags.direction = st.flags.direction ∧
    (scaswData st).flags.interrupt = st.flags.interrupt ∧
    (scaswData st).flags.trap = st.flags.trap := ⟨rfl,rfl,rfl⟩

private theorem word_sub_zero (x y : Word) : x-y=0 ↔ x=y := by
  have xb := x.isLt
  have yb := y.isLt
  have zero : (0 : Word).toNat = 0 := by decide
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_sub,zero] at number
    omega
  · intro equal
    subst y
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,zero]
    omega

private theorem byte_sub_zero (x y : Byte) : x-y=0 ↔ x=y := by
  have xb := x.isLt
  have yb := y.isLt
  have zero : (0 : Byte).toNat = 0 := by decide
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_sub,zero] at number
    omega
  · intro equal
    subst y
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,zero]
    omega

/-- Assoc's JE/JNE condition tests equality of actual encoded words. Pointer
identity follows only after applying the bounded heap encoding relation. -/
theorem scaswData_zero (st : State) :
    (scaswData st).flags.zero = true ↔
      st.regs .ax = loadWord st .es (st.regs .di) := by
  change ((st.regs .ax-loadWord st .es (st.regs .di)) == 0) = true ↔ _
  simp only [beq_iff_eq]
  exact word_sub_zero _ _

theorem cmpsbData_zero (st : State) :
    (cmpsbData st).flags.zero = true ↔
      st.memory (physical (st.segments .ds) (st.regs .si)) =
      st.memory (physical (st.segments .es) (st.regs .di)) := by
  change ((st.memory (physical (st.segments .ds) (st.regs .si))-
    st.memory (physical (st.segments .es) (st.regs .di))) == 0) = true ↔ _
  simp only [beq_iff_eq]
  exact byte_sub_zero _ _

/-- Every repeated comparison preserves the input memory, segment values,
IP and control flags. No BIOS or interrupt transition is hidden in the loop. -/
theorem repeCmpsbLoop_frame (count : Nat) (st : State) :
    (repeCmpsbLoop count st).memory = st.memory ∧
    (repeCmpsbLoop count st).segments = st.segments ∧
    (repeCmpsbLoop count st).ip = st.ip ∧
    (repeCmpsbLoop count st).flags.direction = st.flags.direction ∧
    (repeCmpsbLoop count st).flags.interrupt = st.flags.interrupt ∧
    (repeCmpsbLoop count st).flags.trap = st.flags.trap := by
  induction count generalizing st with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ count ih =>
    let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
    have action : repeCmpsbLoop (count+1) st =
        if compared.flags.zero then repeCmpsbLoop count compared else compared := rfl
    by_cases equal : compared.flags.zero = true
    · simp only [action, if_pos equal]
      exact ih compared
    · simp only [action, if_neg equal]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.lodswData_registers
#print axioms SectorLisp.X86.lodswData_flags
#print axioms SectorLisp.X86.lodsbData_value
#print axioms SectorLisp.X86.lodsbData_flags
#print axioms SectorLisp.X86.stosbData_frame
#print axioms SectorLisp.X86.scaswData_registers
#print axioms SectorLisp.X86.scaswData_memory
#print axioms SectorLisp.X86.scaswData_control_flags
#print axioms SectorLisp.X86.scaswData_zero
#print axioms SectorLisp.X86.cmpsbData_zero
#print axioms SectorLisp.X86.repeCmpsbLoop_frame
