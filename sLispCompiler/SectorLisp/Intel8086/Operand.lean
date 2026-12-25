import SectorLisp.Intel8086.State

/-!
1979 Intel 8086 operand forms: printed 4-18--4-21.
This draft is independent of SectorLisp.X86 decoding.
A displacement is a 16-bit modular addend; its encoded width is retained.
Prefix order is retained. No modern instruction-length limit is imposed.
-/

namespace SectorLisp.Intel8086

inductive Width where
  | byte | word
  deriving DecidableEq, Repr

def Width.bits : Width → Nat
  | .byte => 8
  | .word => 16

abbrev Value (width : Width) := BitVec width.bits

def Register : Width → Type
  | .byte => ByteReg
  | .word => Reg

inductive EAForm where
  | bxsi | bxdi | bpsi | bpdi | si | di | bp | bx | direct
  deriving DecidableEq, Repr

inductive DisplacementEncoding where
  | none | byte | word
  deriving DecidableEq, Repr

structure EA16 where
  form : EAForm
  displacement : Word
  displacementEncoding : DisplacementEncoding
  deriving DecidableEq, Repr

def EA16.defaultSegment (address : EA16) : Segment :=
  match address.form with
  | .bpsi | .bpdi | .bp => .ss
  | _ => .ds

inductive Operand (width : Width) where
  | reg (register : Register width)
  | mem (address : EA16)

inductive Source (width : Width) where
  | operand (operand : Operand width)
  | immediate (value : Value width)

inductive RepeatKind where
  | f2 | f3
  deriving DecidableEq, Repr

inductive RawPrefix where
  | segment (segment : Segment)
  | repeat (kind : RepeatKind)
  | lock
  deriving DecidableEq, Repr

abbrev RawPrefixes := List RawPrefix

/- These are parser classifications, not hardware exception assertions.
The manual's multiple-prefix interrupted-REP restart caveat is retained
for the machine semantics rather than erased by prefix normalization. -/
inductive PrefixAssessment where
  | none
  | single
  | combined
  | repeatedClass
  deriving DecidableEq, Repr

def RawPrefix.sameClass : RawPrefix → RawPrefix → Bool
  | .segment _, .segment _ => true
  | .repeat _, .repeat _ => true
  | .lock, .lock => true
  | _, _ => false

def assessPrefixes (raw : RawPrefixes) : PrefixAssessment :=
  if raw.isEmpty then .none
  else if raw.length = 1 then .single
  else if raw.any (fun item => (raw.filter (RawPrefix.sameClass item)).length > 1)
    then .repeatedClass
  else .combined

end SectorLisp.Intel8086

