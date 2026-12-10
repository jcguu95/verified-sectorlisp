import SectorLisp.X86.GetTokenSites

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Unsigned CMP's defined ZF tests the actual byte equality. -/
theorem token_byte_cmp_zero (left right : Byte) (flags : Flags) :
    (byteAluFlags .cmp left right flags).zero=true ↔ left=right := by
  change ((left-right)==0)=true ↔ left=right
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have leftBound := left.isLt
    have rightBound := right.isLt
    simp only [BitVec.toNat_sub,show (0 : Byte).toNat=0 from by decide] at numeric
    omega
  · intro equal
    rw [equal]
    simp

/-- JBE after unsigned byte CMP is derived from the real byte order. -/
theorem token_byte_cmp_below (left right : Byte) (flags : Flags) :
    conditionHolds (byteAluFlags .cmp left right flags) .belowOrEqual=decide (left.toNat≤right.toNat) := by
  change ((byteAluFlags .cmp left right flags).carry || (byteAluFlags .cmp left right flags).zero)=_
  by_cases below : left.toNat≤right.toNat
  · rw [show decide (left.toNat≤right.toNat)=true from by simp [below]]
    by_cases less : left.toNat<right.toNat
    · rw [(byte_cmp_carry left right flags).mpr less]
      rfl
    · have same : left=right := BitVec.eq_of_toNat_eq (by omega)
      rw [(token_byte_cmp_zero left right flags).mpr same]
      simp
  · rw [show decide (left.toNat≤right.toNat)=false from by simp [below]]
    have carry : (byteAluFlags .cmp left right flags).carry=false := by
      change decide (left.toNat<right.toNat)=false
      simp [show ¬left.toNat<right.toNat from by omega]
    have zero : (byteAluFlags .cmp left right flags).zero=false := by
      cases value : (byteAluFlags .cmp left right flags).zero with
      | false => rfl
      | true =>
        have same := (token_byte_cmp_zero left right flags).mp value
        exact False.elim (below (by rw [same]; exact Nat.le_refl _))
    rw [carry,zero]
    rfl

/-- The opposite JA test uses the same defined CF/ZF values. -/
theorem token_byte_cmp_above (left right : Byte) (flags : Flags) :
    conditionHolds (byteAluFlags .cmp left right flags) .above=decide (right.toNat<left.toNat) := by
  have below := token_byte_cmp_below left right flags
  change (!((byteAluFlags .cmp left right flags).carry || (byteAluFlags .cmp left right flags).zero))=_
  change ((byteAluFlags .cmp left right flags).carry || (byteAluFlags .cmp left right flags).zero)=decide (left.toNat≤right.toNat) at below
  rw [below]
  by_cases above : right.toNat<left.toNat
  · have notBelow : ¬left.toNat≤right.toNat := by omega
    simp [above,notBelow]
  · have isBelow : left.toNat≤right.toNat := by omega
    simp [above,isBelow]

/-- The semantic branch and budget depend on old AL and new DL, before any
CPU trace is chosen. These are the three actual comparisons105/109/113. -/
def tokenDecisionTarget (old new : Byte) : Word :=
  if old.toNat≤32 then 88 else if old.toNat≤41 then 118 else if 41<new.toNat then 88 else 118

def tokenDecisionCount (old : Byte) : Nat :=
  if old.toNat≤32 then 2 else if old.toNat≤41 then 4 else 6

end SectorLisp.X86

#print axioms SectorLisp.X86.token_byte_cmp_zero
#print axioms SectorLisp.X86.token_byte_cmp_below
#print axioms SectorLisp.X86.token_byte_cmp_above
