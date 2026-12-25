import SectorLisp.Intel8086.Arithmetic
import SectorLisp.Intel8086.MemoryIO

namespace SectorLisp.Intel8086.StringData

/-- One actual byte/word iteration. The bus layer supplies source/destination
values and performs any MOVS/STOS write before this register/flag finisher.
This kernel never substitutes a pure RAM load for a stateful MMIO read. -/
def elementSize : Width → Word
  | .byte => 1
  | .word => 2

def nextIndex (width : Width) (st : ArchitecturalState) (register : Reg) : Word :=
  if st.flags.direction then st.regs register - elementSize width
  else st.regs register + elementSize width

def updateIndices (operation : StringOperation) (width : Width)
    (st : ArchitecturalState) : ArchitecturalState :=
  match operation with
  | .movs | .cmps => SectorLisp.X86.setReg
      (SectorLisp.X86.setReg st .si (nextIndex width st .si)) .di (nextIndex width st .di)
  | .stos | .scas => SectorLisp.X86.setReg st .di (nextIndex width st .di)
  | .lods => SectorLisp.X86.setReg st .si (nextIndex width st .si)

/-- CMPS subtracts source-string data minus destination-string data. SCAS
subtracts destination-string data from the actual accumulator. The old carry
is not used as an arithmetic borrow for either comparison. -/
def finishIteration (operation : StringOperation) (width : Width)
    (st : ArchitecturalState) (source destination : Value width) : ArchitecturalState :=
  let indexed := updateIndices operation width st
  match operation with
  | .movs | .stos => indexed
  | .lods => writeAccumulator width indexed source
  | .cmps =>
      { indexed with
        flags := Arithmetic.carryFlags width .sbb
          source destination { st.flags with carry := false } }
  | .scas =>
      { indexed with
        flags := Arithmetic.carryFlags width .sbb
          (readAccumulator width st) destination { st.flags with carry := false } }

/-- Source may have a segment override; destination is fixed ES:DI. Each
physical word spans consecutive physical bytes; SI/DI themselves wrap at
sixteen bits only after the completed iteration. -/
def sourceTarget (st : ArchitecturalState) (override : Option Segment) : Address :=
  SectorLisp.X86.physical (st.segments (override.getD .ds)) (st.regs .si)

def destinationTarget (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .es) (st.regs .di)

/-- REP decrements CX once after an actually performed iteration. The
controller must test incoming CX=0 before starting any read/write iteration;
this arithmetic helper is not an assumed successful repeated run. -/
def decrementRepeatCount (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.setReg st .cx (st.regs .cx - 1)

/-- Evaluate after the iteration's CX decrement and comparison flags. F2 is
not silently treated as unconditional REP for non-comparing strings; those
prefix/form combinations require the explicit validation/source policy. -/
def repeatContinues (repeatKind : RepeatKind) (operation : StringOperation)
    (after : ArchitecturalState) : Option Bool :=
  let nonzero := (after.regs .cx) != 0
  match operation, repeatKind with
  | .cmps, .f3 | .scas, .f3 => some (nonzero && after.flags.zero)
  | .cmps, .f2 | .scas, .f2 => some (nonzero && !after.flags.zero)
  | .movs, .f3 | .stos, .f3 | .lods, .f3 => some nonzero
  | .movs, .f2 | .stos, .f2 | .lods, .f2 => none

theorem updateIndices_frame (operation : StringOperation) (width : Width)
    (st : ArchitecturalState) :
    (updateIndices operation width st).memory = st.memory ∧
    (updateIndices operation width st).segments = st.segments ∧
    (updateIndices operation width st).ip = st.ip ∧
    (updateIndices operation width st).flags = st.flags := by
  cases operation <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem finishIteration_control (operation : StringOperation) (width : Width)
    (st : ArchitecturalState) (source destination : Value width) :
    (finishIteration operation width st source destination).memory = st.memory ∧
    (finishIteration operation width st source destination).segments = st.segments ∧
    (finishIteration operation width st source destination).ip = st.ip ∧
    (finishIteration operation width st source destination).flags.direction = st.flags.direction ∧
    (finishIteration operation width st source destination).flags.interrupt = st.flags.interrupt ∧
    (finishIteration operation width st source destination).flags.trap = st.flags.trap := by
  cases operation <;> cases width <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.StringData

#print axioms SectorLisp.Intel8086.StringData.updateIndices_frame
#print axioms SectorLisp.Intel8086.StringData.finishIteration_control
