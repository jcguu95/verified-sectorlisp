import SectorLisp.Intel8086.Arithmetic

namespace SectorLisp.Intel8086.MultiplyDivide

open Arithmetic

/-- Intel1979 printed2-36/37. All six arithmetic flags may be undefined
following DIV/IDIV; the caller supplies those choices independently. Control
flags are never taken from that choice. This is a pure result kernel: no IP,
operand read, architectural exception entry or destination write occurs here. -/
def undefinedArithmeticFlags (old choice : Flags) : Flags :=
  {old with
    carry := choice.carry
    parity := choice.parity
    auxiliary := choice.auxiliary
    zero := choice.zero
    sign := choice.sign
    overflow := choice.overflow}

def encodeSigned (bits : Nat) (value : Int) : BitVec bits :=
  BitVec.ofNat bits (if value < 0 then
    2^bits - value.natAbs % 2^bits else value.natAbs % 2^bits)

structure Product (width : Width) where
  low : Value width
  high : Value width
  flags : Flags

/-- The width is that of the source and accumulator. The result is twice
that width, partitioned into AX for byte form or DX:AX for word form by the
separate architectural write layer. -/
def unsignedMultiply (width : Width) (left right : Value width)
    (old undefined : Flags) : Product width :=
  let total := left.toNat * right.toNat
  let upper := total / modulus width
  let significant := decide (upper ≠ 0)
  {low := BitVec.ofNat width.bits total
   high := BitVec.ofNat width.bits upper
   flags := {undefinedArithmeticFlags old undefined with
     carry := significant, overflow := significant}}

/-- CF=OF precisely when the upper half is not the sign extension of the
lower half. A signed product fits in the original width iff that extension
is redundant. AF/PF/SF/ZF remain independent undefined choices. -/
def signedMultiply (width : Width) (left right : Value width)
    (old undefined : Flags) : Product width :=
  let total := signedValue width left * signedValue width right
  let encoded := encodeSigned (2 * width.bits) total
  let half := (modulus width / 2 : Int)
  let significant := decide (total < -half ∨ half <= total)
  {low := BitVec.ofNat width.bits encoded.toNat
   high := BitVec.ofNat width.bits (encoded.toNat / modulus width)
   flags := {undefinedArithmeticFlags old undefined with
     carry := significant, overflow := significant}}

/-- Division errors produce no claimed quotient, remainder or final machine
state. A later control layer must perform the documented type-0 transfer. -/
inductive DivisionOutcome (width : Width) where
  | quotient (value remainder : Value width) (flags : Flags)
  | divideError

/-- The dividend is explicitly double width. Typed destination capacity is
2^width-1. Printed2-37 has FFFFFH for word capacity, contradicting both its
single-word destination and the width; that documentary conflict must remain
visible in the selected source-authority policy. -/
def unsignedDivide (width : Width) (dividend : BitVec (2 * width.bits))
    (divisor : Value width) (old undefined : Flags) : DivisionOutcome width :=
  let quotient := dividend.toNat / divisor.toNat
  if divisor.toNat = 0 ∨ modulus width <= quotient then .divideError
  else .quotient (BitVec.ofNat width.bits quotient)
    (BitVec.ofNat width.bits (dividend.toNat % divisor.toNat))
    (undefinedArithmeticFlags old undefined)

/-- Magnitude division defines truncation towards zero, not floor division.
The remainder is computed from dividend - quotient*divisor and therefore
has the dividend's sign whenever nonzero. -/
def truncateQuotient (dividend divisor : Int) : Int :=
  let magnitude := (dividend.natAbs / divisor.natAbs : Int)
  if decide (dividend < 0) == decide (divisor < 0) then magnitude else -magnitude

def signedWideValue (width : Width) (value : BitVec (2 * width.bits)) : Int :=
  let bound := 2 ^ (2 * width.bits)
  if value.toNat < bound / 2 then (value.toNat : Int)
  else (value.toNat : Int) - (bound : Int)

/-- The minimum quotient is explicit source-profile data, not a successful
machine-result premise. This permits a documented policy decision without
silently importing modern x86's signed division boundary. -/
def signedDivideWithMinimum (width : Width) (minimum : Int)
    (dividend : BitVec (2 * width.bits)) (divisor : Value width)
    (old undefined : Flags) : DivisionOutcome width :=
  let numerator := signedWideValue width dividend
  let denominator := signedValue width divisor
  let quotient := truncateQuotient numerator denominator
  let maximum := (modulus width / 2 : Int) - 1
  if denominator = 0 ∨ quotient < minimum ∨ maximum < quotient then .divideError
  else .quotient (encodeSigned width.bits quotient)
    (encodeSigned width.bits (numerator - quotient * denominator))
    (undefinedArithmeticFlags old undefined)

/-- This wrapper follows the literal 1979 printed2-37 range: -127..127 and
-32767..32767. It does not assert equivalence with later manuals or hardware. -/
def signedDivideManual1979 (width : Width)
    (dividend : BitVec (2 * width.bits)) (divisor : Value width)
    (old undefined : Flags) : DivisionOutcome width :=
  signedDivideWithMinimum width (1 - (modulus width / 2 : Int))
    dividend divisor old undefined

theorem undefinedArithmeticFlags_control (old choice : Flags) :
    (undefinedArithmeticFlags old choice).direction = old.direction ∧
    (undefinedArithmeticFlags old choice).interrupt = old.interrupt ∧
    (undefinedArithmeticFlags old choice).trap = old.trap := ⟨rfl,rfl,rfl⟩

end SectorLisp.Intel8086.MultiplyDivide

#print axioms SectorLisp.Intel8086.MultiplyDivide.undefinedArithmeticFlags_control
