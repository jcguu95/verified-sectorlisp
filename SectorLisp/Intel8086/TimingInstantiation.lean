import SectorLisp.Intel8086.TimingEncodedLookup
import SectorLisp.Intel8086.Timing
import SectorLisp.Intel8086.ControlFlow

namespace SectorLisp.Intel8086.TimingRows

/-- Nominal table formulas after binding actual EA/condition/oldCL.
Ranges remain ranges. Repeat/WAIT retain a count variable until actual
iteration or wait-test histories are bound by a separate refinement. -/
inductive InstantiatedClocks where
  | fixed (clocks : Nat)
  | range (minimum maximum : Nat)
  | repeat (setup perCompletedIteration : Nat)
  | wait (base perInactiveTest : Nat)
  deriving DecidableEq, Repr

structure NominalTiming where
  classification : ClassifiedRow
  clocks : InstantiatedClocks
  /-- Four clocks per actual odd logical16bit word reference remain to be
  charged by a trace refinement. No arbitrary target list is accepted here. -/
  actualWordChargesPending : Bool
  /-- Table nominal clocks are not full EU/BIU overlap or elapsed clocks. -/
  elapsedClockRefinementPending : Bool

private def operandEA {width : Width} : Operand width → Option EA16
  | .reg _ => none | .mem address => some address

private def sourceEA {width : Width} : Source width → Option EA16
  | .immediate _ => none | .operand operand => operandEA operand

private def binaryEA {width : Width} (destination : Operand width)
    (source : Source width) : Option EA16 :=
  match operandEA destination with
  | some address => some address | none => sourceEA source

/-- The address descriptor comes from the actual typed decoded operand.
There is no arbitrary caller-supplied EA or effective-address cost. -/
private def instructionEA : Instruction → Option EA16
  | .mov _ destination source => binaryEA destination source
  | .alu _ _ destination source => binaryEA destination source
  | .test _ left right => binaryEA left right
  | .xchg _ left right => match operandEA left with
      | some address => some address | none => operandEA right
  | .movFromSegment destination _ => operandEA destination
  | .movToSegment _ source => operandEA source
  | .push source => operandEA source
  | .pop destination => operandEA destination
  | .lea _ address | .lds _ address | .les _ address => some address
  | .unary _ _ operand | .multiplyDivide _ _ operand | .shiftRotate _ _ operand _ =>
      operandEA operand
  | .callNear (.indirect operand) | .jumpNear (.indirect operand) => operandEA operand
  | .callFar (.indirect address) | .jumpFar (.indirect address) => some address
  | .escape _ (.memory address) => some address
  | _ => none

private def boundEA (instruction : Instruction) : Except LookupError Nat :=
  match instructionEA instruction with
  | some address => .ok (Timing.eaClocks address)
  | none => .error (.unresolved "EA timing expression has no actual memory/address operand")

def oldShiftCount (before : ArchitecturalState) : ShiftCount → Byte
  | .one => 1 | .cl => SectorLisp.X86.readByteReg before .cl

private def actualCondition (before : ArchitecturalState) :
    Instruction → Except LookupError Bool
  | .conditionalJump condition _ => .ok (ControlFlow.conditionHolds before.flags condition)
  | .loop condition _ => .ok (ControlFlow.loopTaken before condition)
  | .into => .ok before.flags.overflow
  | _ => .error (.unresolved "conditional timing row lacks its actual conditional instruction")

private def actualCount (before : ArchitecturalState) :
    Instruction → Except LookupError Nat
  | .shiftRotate _ _ _ count => .ok (oldShiftCount before count).toNat
  | _ => .error (.unresolved "shift timing row lacks its actual shift-count instruction")

private def simplePrefixCharge : RawPrefixes → Except LookupError Nat
  | [] => .ok 0
  | .segment _ :: rest | .lock :: rest => do
      let remaining ← simplePrefixCharge rest
      return 2 + remaining
  | .repeat _ :: _ => .error (.unresolved "REP2 and repeated-string setup9 composition needs a source authority rule")

private def instantiate (classified : ClassifiedRow) (before : ArchitecturalState) :
    Except LookupError InstantiatedClocks := do
  let prefixCharge ← simplePrefixCharge classified.decoded.rawPrefixes
  let instruction := classified.decoded.instruction
  match classified.row.clocks with
  | .fixed base => return .fixed (base + prefixCharge)
  | .ea base =>
      let ea ← boundEA instruction
      return .fixed (base + ea + prefixCharge)
  | .range minimum maximum usesEA =>
      let ea ← if usesEA then boundEA instruction else .ok 0
      return .range (minimum + ea + prefixCharge) (maximum + ea + prefixCharge)
  | .conditional taken notTaken =>
      let condition ← actualCondition before instruction
      return .fixed ((if condition then taken else notTaken) + prefixCharge)
  | .shift base perBit usesEA =>
      let count ← actualCount before instruction
      let ea ← if usesEA then boundEA instruction else .ok 0
      return .fixed (base + perBit * count + ea + prefixCharge)
  | .repeat setup perCompletedIteration =>
      return .repeat (setup + prefixCharge) perCompletedIteration
  | .wait base perInactiveTest =>
      return .wait (base + prefixCharge) perInactiveTest

/-- Actualbytes determine the source row; actualprestate determines
conditions/oldCL. This is a nominal-table binding, not an ISA cost theorem.
Odd-word charges and full bus/microclock refinement remain explicit. -/
def nominalTiming (input : List Byte) (before : ArchitecturalState) :
    Except LookupError NominalTiming := do
  let classified ← lookup input
  let clocks ← instantiate classified before
  return ⟨classified, clocks, true, true⟩

theorem one_shift_count (before : ArchitecturalState) : oldShiftCount before .one = 1 := rfl

theorem full_old_CL (before : ArchitecturalState) :
    oldShiftCount before .cl = SectorLisp.X86.readByteReg before .cl := rfl

end SectorLisp.Intel8086.TimingRows

#print axioms SectorLisp.Intel8086.TimingRows.one_shift_count
#print axioms SectorLisp.Intel8086.TimingRows.full_old_CL
