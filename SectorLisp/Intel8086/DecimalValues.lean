import SectorLisp.Intel8086.Arithmetic

namespace SectorLisp.Intel8086.DecimalValues

/-- These kernels cover only the valid packed/unpacked decimal arithmetic
explicitly described in Intel1979 printed2-35..38. They are NOT total ISA
state transitions: prior binary-operation flags/history, invalid BCD inputs
and the DAA OF prose/table conflict remain separate source-policy work. -/
abbrev DecimalDigit := Fin 10
abbrev PackedDecimal := Fin 100

structure Digits where
  al : Byte
  ah : Byte

structure Adjusted extends Digits where
  auxiliary : Bool
  carry : Bool

def packedByte (value : Nat) : Byte :=
  BitVec.ofNat 8 (16 * (value / 10) + value % 10)

/-- AAA's valid unpacked addition: clear the high nibble of AL and increment
AH exactly on decimal digit carry. AF and CF have the same value. -/
def aaaValues (left right : DecimalDigit) (oldAH : Byte) : Adjusted :=
  let total := left.val + right.val
  let carry := decide (10 <= total)
  {al := BitVec.ofNat 8 (total % 10)
   ah := BitVec.ofNat 8 (oldAH.toNat + carry.toNat)
   auxiliary := carry
   carry := carry}

/-- AAS's valid unpacked subtraction: borrow decrements AH, and the decimal
remainder in AL has its high nibble cleared. AF and CF agree. -/
def aasValues (left right : DecimalDigit) (oldAH : Byte) : Adjusted :=
  let borrow := decide (left.val < right.val)
  {al := BitVec.ofNat 8 ((10 + left.val - right.val) % 10)
   ah := BitVec.ofNat 8 (256 + oldAH.toNat - borrow.toNat)
   auxiliary := borrow
   carry := borrow}

/-- DAA after adding two valid packed decimal values. This states the
specified corrected value; it does not choose an algorithm on arbitrary
AL/AF/CF inputs or prescribe the conflicting OF table entry. -/
def daaValues (left right : PackedDecimal) (oldAH : Byte) : Adjusted :=
  let total := left.val + right.val
  {al := packedByte (total % 100)
   ah := oldAH
   auxiliary := decide (10 <= left.val % 10 + right.val % 10)
   carry := decide (100 <= total)}

def dasValues (left right : PackedDecimal) (oldAH : Byte) : Adjusted :=
  {al := packedByte ((100 + left.val - right.val) % 100)
   ah := oldAH
   auxiliary := decide (left.val % 10 < right.val % 10)
   carry := decide (left.val < right.val)}

/-- AAM after multiplying two valid unpacked decimal digits. Result flags
need an explicit source decision about the stated result width; no undefined
AF/CF/OF or machine state is claimed here. -/
def aamValues (left right : DecimalDigit) : Digits :=
  let product := left.val * right.val
  {al := BitVec.ofNat 8 (product % 10), ah := BitVec.ofNat 8 (product / 10)}

/-- AAD combines two valid unpacked digits into a binary AL numerator and
clears AH, before a later DIV instruction. -/
def aadValues (high low : DecimalDigit) : Digits :=
  {al := BitVec.ofNat 8 (10 * high.val + low.val), ah := 0}

/-- Carry/borrow-aware forms also cover valid decimal operands after ADC/SBB.
The previous operation's input carry is a history witness, not the current CF. -/
def aaaWithCarry (left right : DecimalDigit) (input : Bool) (oldAH : Byte) : Adjusted :=
  let total := left.val + right.val + input.toNat
  let carry := decide (10 <= total)
  {al := BitVec.ofNat 8 (total % 10)
   ah := BitVec.ofNat 8 (oldAH.toNat + carry.toNat)
   auxiliary := carry
   carry := carry}

def aasWithBorrow (left right : DecimalDigit) (input : Bool) (oldAH : Byte) : Adjusted :=
  let borrow := decide (left.val < right.val + input.toNat)
  {al := BitVec.ofNat 8 ((10 + left.val - (right.val + input.toNat)) % 10)
   ah := BitVec.ofNat 8 (256 + oldAH.toNat - borrow.toNat)
   auxiliary := borrow
   carry := borrow}

def daaWithCarry (left right : PackedDecimal) (input : Bool) (oldAH : Byte) : Adjusted :=
  let total := left.val + right.val + input.toNat
  {al := packedByte (total % 100)
   ah := oldAH
   auxiliary := decide (10 <= left.val % 10 + right.val % 10 + input.toNat)
   carry := decide (100 <= total)}

def dasWithBorrow (left right : PackedDecimal) (input : Bool) (oldAH : Byte) : Adjusted :=
  {al := packedByte ((100 + left.val - (right.val + input.toNat)) % 100)
   ah := oldAH
   auxiliary := decide (left.val % 10 < right.val % 10 + input.toNat)
   carry := decide (left.val < right.val + input.toNat)}

end SectorLisp.Intel8086.DecimalValues
