import SectorLisp.Intel8086.Operand
import SectorLisp.Intel8086.BusAccess

namespace SectorLisp.Intel8086
namespace Timing

/-- Intel1979 Table2-20, printed2-51. Encoded displacement presence matters
even when its numeric value is zero. A direct address always costs6.
Instruction-form/ModR/M well-formedness is a separate correspondence proof. -/
def displacementClocks : DisplacementEncoding → Nat
  | .none => 0
  | .byte | .word => 4

def eaClocks (address : EA16) : Nat :=
  match address.form with
  | .direct => 6
  | .bx | .bp | .si | .di => 5 + displacementClocks address.displacementEncoding
  | .bxsi | .bpdi => 7 + displacementClocks address.displacementEncoding
  | .bpsi | .bxdi => 8 + displacementClocks address.displacementEncoding

def segmentOverrideClocks : Option Segment → Nat
  | none => 0
  | some _ => 2

/-- Table2-21 counts logical16-bit references, not arbitrary pairs of byte
beats. The target of each actual ReadWord/WriteWord determines its odd-address
penalty. This module is8086-only:8088 word references have another rule. -/
def oddWordClocks (target : BusAccess.Target) : Nat :=
  if target.aligned then 0 else 4

def wordReferenceClocks (targets : List BusAccess.Target) : Nat :=
  (targets.map oddWordClocks).sum

/-- Table2-21's base row assumes a prefetched instruction. The caller binds
that row to the actual encoded form; a free number is not an ISA cost proof.
Control-transfer rows already include target fetch/queue reinitialization.
This estimate is NOT an exact elapsed-time model. It must not add all fetch
waits blindly: EU/BIU overlap and Table4-37's aborted preparation remain open. -/
structure TableEstimate where
  baseRowClocks : Nat
  memoryEA : Option EA16
  segmentOverride : Option Segment
  wordReferences : List BusAccess.Target

def estimate (data : TableEstimate) : Nat :=
  data.baseRowClocks + (data.memoryEA.map eaClocks).getD 0 +
    segmentOverrideClocks data.segmentOverride + wordReferenceClocks data.wordReferences

theorem direct_address_six (displacement : Word) (encoding : DisplacementEncoding) :
    eaClocks ⟨.direct, displacement, encoding⟩ = 6 := rfl

theorem base_index_seven (displacement : Word) :
    eaClocks ⟨.bxsi, displacement, .none⟩ = 7 ∧
    eaClocks ⟨.bpdi, displacement, .none⟩ = 7 := ⟨rfl, rfl⟩

theorem base_index_eight (displacement : Word) :
    eaClocks ⟨.bpsi, displacement, .none⟩ = 8 ∧
    eaClocks ⟨.bxdi, displacement, .none⟩ = 8 := ⟨rfl, rfl⟩

theorem zero_displacement_still_charged :
    eaClocks ⟨.bxsi, 0, .byte⟩ = 11 ∧ eaClocks ⟨.bpsi, 0, .word⟩ = 12 := ⟨rfl, rfl⟩

theorem override_two (segment : Segment) : segmentOverrideClocks (some segment) = 2 := rfl

theorem aligned_word_no_extra (target : BusAccess.Target) (aligned : target.aligned = true) :
    oddWordClocks target = 0 := by simp [oddWordClocks, aligned]

theorem odd_word_four_extra (target : BusAccess.Target) (odd : target.aligned = false) :
    oddWordClocks target = 4 := by simp [oddWordClocks, odd]

end Timing
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.Timing.direct_address_six
#print axioms SectorLisp.Intel8086.Timing.base_index_seven
#print axioms SectorLisp.Intel8086.Timing.base_index_eight
#print axioms SectorLisp.Intel8086.Timing.zero_displacement_still_charged
#print axioms SectorLisp.Intel8086.Timing.override_two
#print axioms SectorLisp.Intel8086.Timing.aligned_word_no_extra
#print axioms SectorLisp.Intel8086.Timing.odd_word_four_extra
