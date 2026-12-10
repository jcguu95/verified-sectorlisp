import SectorLisp.X86.RuntimeCode
import SectorLisp.X86.HeapRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- A symbol denotes a bounded NUL-terminated byte name at its exact assembly
offset. This relation neither identifies distinct offsets with equal spellings
nor assumes that arbitrary atom words were produced by Intern. -/
structure SymbolName (st : State) (offset : Nat) (name : List Byte) : Prop where
  bound : offset + name.length < 32768
  nonzero : ∀ byte ∈ name, byte ≠ 0
  bytes : ∀ i (inside : i < name.length),
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))) = name[i]
  terminator : st.memory
    (physical (st.segments .ds) (BitVec.ofNat 16 (offset+name.length))) = 0

abbrev SymbolNames := Nat → Option (List Byte)

/-- The abstract table retains assembly offsets. All represented names,
including their terminators, lie below the actual symbol frontier. -/
def SymbolTableRep (st : State) (names : SymbolNames) (symbolEnd : Nat) : Prop :=
  ∀ offset name, names offset = some name →
    offset+name.length < symbolEnd ∧ SymbolName st offset name

/-- Decoded names are an observation of an offset-labelled Lisp tree. The
heap and pointer representation is kept separately so EQ retains identity. -/
inductive NamedValue where
  | atom : List Byte → NamedValue
  | cons : NamedValue → NamedValue → NamedValue

inductive NamesValue (names : SymbolNames) : Value → NamedValue → Prop where
  | atom {offset name} : names offset = some name →
      NamesValue names (.atom offset) (.atom name)
  | cons {car cdr namedCar namedCdr} : NamesValue names car namedCar →
      NamesValue names cdr namedCdr →
      NamesValue names (.cons car cdr) (.cons namedCar namedCdr)

/-- Byte preservation transports the concrete name relation, including the
terminator; no reader/printer implementation theorem is assumed. -/
theorem symbolName_frame {st out : State} {offset : Nat} {name : List Byte}
    (represented : SymbolName st offset name)
    (frame : ∀ i, i ≤ name.length →
      out.memory (physical (out.segments .ds) (BitVec.ofNat 16 (offset+i))) =
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i)))) :
    SymbolName out offset name := by
  refine ⟨represented.bound,represented.nonzero,?_,?_⟩
  · intro i inside
    exact (frame i (by omega)).trans (represented.bytes i inside)
  · exact (frame name.length (Nat.le_refl _)).trans represented.terminator

/-- The name relation follows from exact fixed-image bytes, without running a
reader or treating its output as an oracle. -/
theorem runtime_symbol_name {st : State} {offset : Nat} {name : List Byte}
    (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0)
    (inside : offset+name.length < 471)
    (nonzero : ∀ byte ∈ name, byte ≠ 0)
    (bytes : ∀ i : Fin name.length, binaryByte (offset+i.val) = name[i.val].toNat)
    (terminator : binaryByte (offset+name.length) = 0) :
    SymbolName st offset name := by
  have sameSegment : st.segments .ds = st.segments .cs := ds.trans cs.symm
  refine ⟨by omega,nonzero,?_,?_⟩
  · intro i bound
    apply BitVec.eq_of_toNat_eq
    rw [sameSegment]
    exact (loaded (offset+i) (by omega)).trans (bytes ⟨i,bound⟩)
  · apply BitVec.eq_of_toNat_eq
    rw [sameSegment]
    exact (loaded (offset+name.length) inside).trans terminator

inductive BuiltinSymbol where
  | nil | truth | quote | cond | read | print | car | cdr | cons | eq | atom
  deriving DecidableEq, Repr

def builtinSymbolOffset : BuiltinSymbol → Nat
  | .nil => 0
  | .truth => 4
  | .quote => 12
  | .cond => 18
  | .read => 23
  | .print => 28
  | .car => 34
  | .cdr => 38
  | .cons => 42
  | .eq => 47
  | .atom => 50

/-- Literal CP-437 bytes in the fixed image; ASCII letters have the same byte
values. Naming does not impose Unicode or case-folding on Intern. -/
def builtinSymbolName : BuiltinSymbol → List Byte
  | .nil => [78,73,76]
  | .truth => [84]
  | .quote => [81,85,79,84,69]
  | .cond => [67,79,78,68]
  | .read => [82,69,65,68]
  | .print => [80,82,73,78,84]
  | .car => [67,65,82]
  | .cdr => [67,68,82]
  | .cons => [67,79,78,83]
  | .eq => [69,81]
  | .atom => [65,84,79,77]

/-- Every builtin offset is related to its actual fixed-image name and NUL.
These are memory facts, not evaluator correctness assumptions. -/
theorem runtime_builtin_symbol_name {st : State}
    (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0)
    (symbol : BuiltinSymbol) :
    SymbolName st (builtinSymbolOffset symbol) (builtinSymbolName symbol) := by
  cases symbol <;> exact runtime_symbol_name loaded cs ds
    (by decide) (by decide) (by decide) (by decide)

end SectorLisp.X86

#print axioms SectorLisp.X86.symbolName_frame
#print axioms SectorLisp.X86.runtime_symbol_name
#print axioms SectorLisp.X86.runtime_builtin_symbol_name
