import SectorLisp.X86.ForwardBytes
import SectorLisp.X86.StringData

namespace SectorLisp.X86

/-- Updating CX commutes with a single MOVSB data action. This equality covers
both DF directions and modular indices; it is not an interrupt microstep claim. -/
theorem movsbData_setReg_cx (st : State) (value : Word) :
    movsbData (setReg st .cx value) = setReg (movsbData st) .cx value := by
  cases st
  simp only [movsbData, setReg, setMemory]
  congr 1
  funext r
  cases r <;> rfl

/-- CMPSB obtains its operands and status flags independently of CX. -/
theorem cmpsbData_setReg_cx (st : State) (value : Word) :
    cmpsbData (setReg st .cx value) = setReg (cmpsbData st) .cx value := by
  cases st
  simp only [cmpsbData, stringDelta, setFlags, setReg]
  congr 1
  funext r
  cases r <;> rfl

/-- The CX-before-operation ordering in Intel Figure 2-33, represented at
completed byte-operation boundaries. Async interrupt/resume transitions are
outside this definition just as they are outside repMovsbLoop. -/
def repMovsbPredecrementLoop : Nat → State → State
  | 0, st => st
  | count + 1, st =>
      repMovsbPredecrementLoop count (movsbData (setReg st .cx (st.regs .cx - 1)))

/-- Reordering the CX update does not change any completed REP MOVSB state. -/
theorem repMovsbPredecrementLoop_eq (count : Nat) (st : State) :
    repMovsbPredecrementLoop count st = repMovsbLoop count st := by
  induction count generalizing st with
  | zero => rfl
  | succ count ih =>
      simp only [repMovsbPredecrementLoop, repMovsbLoop, movsbData_setReg_cx, ih]

/-- REPE uses the first comparison whenever the initial count is nonzero;
only the new comparison ZF gates a following byte operation. -/
def repeCmpsbPredecrementLoop : Nat → State → State
  | 0, st => st
  | count + 1, st =>
      let compared := cmpsbData (setReg st .cx (st.regs .cx - 1))
      if compared.flags.zero then repeCmpsbPredecrementLoop count compared else compared

/-- The same CX reordering preserves the stop decision and final state of
REPE CMPSB, including a mismatch on the first or last compared byte. -/
theorem repeCmpsbPredecrementLoop_eq (count : Nat) (st : State) :
    repeCmpsbPredecrementLoop count st = repeCmpsbLoop count st := by
  induction count generalizing st with
  | zero => rfl
  | succ count ih =>
      simp only [repeCmpsbPredecrementLoop, repeCmpsbLoop, cmpsbData_setReg_cx, ih]

/-- The instruction's initial CX, including zero, selects the same MOVSB action. -/
theorem repMovsbData_predecrement (st : State) :
    repMovsbData st = repMovsbPredecrementLoop (st.regs .cx).toNat st :=
  (repMovsbPredecrementLoop_eq _ _).symm

/-- The instruction's initial CX and actual new ZF select the same CMPSB action. -/
theorem repeCmpsbData_predecrement (st : State) :
    repeCmpsbData st = repeCmpsbPredecrementLoop (st.regs .cx).toNat st :=
  (repeCmpsbPredecrementLoop_eq _ _).symm

end SectorLisp.X86

#print axioms SectorLisp.X86.movsbData_setReg_cx
#print axioms SectorLisp.X86.cmpsbData_setReg_cx
#print axioms SectorLisp.X86.repMovsbPredecrementLoop_eq
#print axioms SectorLisp.X86.repeCmpsbPredecrementLoop_eq
#print axioms SectorLisp.X86.repMovsbData_predecrement
#print axioms SectorLisp.X86.repeCmpsbData_predecrement
