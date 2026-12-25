import SectorLisp.Intel8086.Arithmetic

namespace SectorLisp.Intel8086.ShiftRotate

open Arithmetic

/-- Intel1979 printed2-39/40: CL is the complete 0..255 count. No modern
five-bit count mask or width-based reduction is used. -/
structure BitStep (width : Width) where
  value : Value width
  carry : Bool

def signBit (width : Width) (value : Value width) : Bool :=
  decide (modulus width / 2 <= value.toNat)

def oneBit (width : Width) (operation : ShiftRotateOperation)
    (before : BitStep width) : BitStep width :=
  let n := before.value.toNat
  let bound := modulus width
  let high := (signBit width before.value).toNat
  let low := n % 2
  let inputCarry := before.carry.toNat
  let next := match operation with
    | .rol => (2*n) % bound + high
    | .ror => n/2 + low*(bound/2)
    | .rcl => (2*n + inputCarry) % bound
    | .rcr => n/2 + inputCarry*(bound/2)
    | .shl => (2*n) % bound
    | .shr => n/2
    | .sar => n/2 + high*(bound/2)
  let carry := match operation with
    | .rol | .rcl | .shl => signBit width before.value
    | .ror | .rcr | .shr | .sar => low == 1
  {value := BitVec.ofNat width.bits next, carry := carry}

/-- Repeated one-bit transitions retain the actual last outgoing bit even
when the count exceeds the operand width. This is not modulo-count execution. -/
def iterate (width : Width) (operation : ShiftRotateOperation) :
    Nat → BitStep width → BitStep width
  | 0, before => before
  | count+1, before => iterate width operation count (oneBit width operation before)

def isRotate : ShiftRotateOperation → Bool
  | .rol | .ror | .rcl | .rcr => true
  | .shl | .shr | .sar => false

def result (width : Width) (operation : ShiftRotateOperation)
    (value : Value width) (old : Flags) (count : Byte) : BitStep width :=
  iterate width operation count.toNat {value := value, carry := old.carry}

/-- Multibit OF and shift AF are explicit independent choices. One-bit OF
is the change in the operand's sign bit as stated in printed2-39. Rotates
preserve PF/AF/ZF/SF. Empty iteration preserves all input flags; this zero-count
rule is an explicit operational policy pending the complete source review. -/
def resultFlags (width : Width) (operation : ShiftRotateOperation)
    (value : Value width) (old : Flags) (count : Byte)
    (undefinedAuxiliary undefinedOverflow : Bool) : Flags :=
  if count.toNat = 0 then old else
  let after := result width operation value old count
  let overflow := if count.toNat = 1 then
    signBit width value != signBit width after.value else undefinedOverflow
  if isRotate operation then {old with carry := after.carry, overflow := overflow}
  else {old with
    carry := after.carry
    overflow := overflow
    auxiliary := undefinedAuxiliary
    parity := lowByteParity after.value.toNat
    zero := after.value == 0
    sign := signBit width after.value}

theorem iterate_zero (width : Width) (operation : ShiftRotateOperation)
    (before : BitStep width) : iterate width operation 0 before = before := rfl

theorem resultFlags_control (width : Width) (operation : ShiftRotateOperation)
    (value : Value width) (old : Flags) (count : Byte)
    (auxiliary overflow : Bool) :
    (resultFlags width operation value old count auxiliary overflow).direction = old.direction ∧
    (resultFlags width operation value old count auxiliary overflow).interrupt = old.interrupt ∧
    (resultFlags width operation value old count auxiliary overflow).trap = old.trap := by
  by_cases zero : count.toNat = 0 <;>
    by_cases single : count.toNat = 1 <;>
    by_cases rotate : isRotate operation = true <;>
    simp [resultFlags, zero, single, rotate]

end SectorLisp.Intel8086.ShiftRotate

#print axioms SectorLisp.Intel8086.ShiftRotate.iterate_zero
#print axioms SectorLisp.Intel8086.ShiftRotate.resultFlags_control
