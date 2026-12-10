import SectorLisp.Intel8086.DecimalAction

namespace SectorLisp.Intel8086.DecimalASCIIFixExample

open DecimalAction DecimalValues

/-- Load this example against the separate r2067 candidate DecimalAction,
not the immutable current4397 source used by the old counterexample. -/
def prior : ArchitecturalState :=
  SectorLisp.X86.setReg (resetArchitectural (fun _ => 0) (fun _ => 0)) .ax 48

def incoming : ArchitecturalState := Arithmetic.carryByteData prior .adc .al 48

theorem actual_ascii_history :
    unpackedAddHistory incoming ⟨0, by simp⟩ ⟨0, by simp⟩ false := by
  refine ⟨⟨3, by simp⟩, ⟨3, by simp⟩, ?_⟩
  exact ⟨rfl, rfl, rfl⟩

theorem valid_zero_output : specifiedOutput .aaa incoming ⟨0, 0⟩ clearedFlags := by
  exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, false, actual_ascii_history, rfl, rfl, rfl⟩

theorem new_validity_accepts_ascii : validInput .aaa incoming :=
  ⟨⟨0, 0⟩, clearedFlags, valid_zero_output⟩

theorem invalid_branch_now_excluded (digits : Digits) :
    ¬ (¬ validInput .aaa incoming ∧ unspecifiedByteBounds .aaa incoming digits) := by
  rintro ⟨invalid, _⟩
  exact invalid new_validity_accepts_ascii

end SectorLisp.Intel8086.DecimalASCIIFixExample

#print axioms SectorLisp.Intel8086.DecimalASCIIFixExample.actual_ascii_history
#print axioms SectorLisp.Intel8086.DecimalASCIIFixExample.valid_zero_output
#print axioms SectorLisp.Intel8086.DecimalASCIIFixExample.new_validity_accepts_ascii
#print axioms SectorLisp.Intel8086.DecimalASCIIFixExample.invalid_branch_now_excluded
