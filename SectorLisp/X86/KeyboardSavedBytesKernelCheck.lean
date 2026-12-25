import SectorLisp.X86.KeyboardActualReturnKernelCheck
import SectorLisp.X86.GetTokenKeyboardCall

namespace SectorLisp.X86.FirmwareKeyboardSavedBytes

/-- A16-bit little-endian read uniquely determines both8-bit RAM bytes. -/
theorem word_bytes {before out : Memory} (address : Address)
    (same : read16 out address=read16 before address) :
    out address=before address ∧ out (address+1)=before (address+1) := by
  have equality:=congrArg BitVec.toNat same
  have a:=(out address).isLt
  have b:=(out (address+1)).isLt
  have c:=(before address).isLt
  have d:=(before (address+1)).isLt
  change ((out address).toNat+256*(out (address+1)).toNat)%65536=
    ((before address).toNat+256*(before (address+1)).toNat)%65536 at equality
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at equality
  constructor
  · apply BitVec.eq_of_toNat_eq;omega
  · apply BitVec.eq_of_toNat_eq;omega

end SectorLisp.X86.FirmwareKeyboardSavedBytes
#print axioms SectorLisp.X86.FirmwareKeyboardSavedBytes.word_bytes
