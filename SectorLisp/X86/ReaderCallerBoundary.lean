import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.InternUntilHeads

namespace SectorLisp.X86

/-- Operational properties needed by a reader caller-return proof. Internal
scanner/caller frames must derive SP at or below the original entry, where
this halt is false. Actual final RET derives SP=original+2, where it is true.
These are predicate properties, not supplied machine traces or postconditions.
They allow new strict-boundary proofs alongside the unchanged exact-boundary
lemmas. No pointwise equivalence between those two predicates is asserted. -/
structure ReaderCallerBoundary (original : State) (halt : State → Prop) : Prop where
  active : ∀ current : State, (current.regs .sp).toNat≤(original.regs .sp).toNat → ¬halt current
  stopped : ∀ current : State, current.regs .sp=original.regs .sp+2 → halt current

/-- The common strict first-return predicate satisfies the operational
boundary properties under the original represented non-wrapping stack bound. -/
theorem reader_caller_boundary_strict {original : State}
    (upper : (original.regs .sp).toNat+1<32768) :
    ReaderCallerBoundary original
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) := by
  refine ⟨?_,?_⟩
  · intro current bounded stopped
    omega
  · intro current stack
    rw [stack]
    change (original.regs .sp).toNat < ((original.regs .sp).toNat + 2) % 65536
    omega

/-- The old exact-word boundary satisfies the same operational properties.
The original upper bound prevents the final +2 from wrapping into an internal
SP. Existing exact-boundary proofs and seals remain unchanged. -/
theorem reader_caller_boundary_exact {original : State}
    (upper : (original.regs .sp).toNat+1<32768) :
    ReaderCallerBoundary original (internCallerBoundary original) := by
  refine ⟨?_,?_⟩
  · intro current bounded stopped
    change current.regs .sp=original.regs .sp+2 at stopped
    rw [stopped] at bounded
    change ((original.regs .sp).toNat + 2) % 65536 ≤ (original.regs .sp).toNat at bounded
    omega
  · intro current stack
    exact stack

/-- A real unchanged-stack caller frame gives activity for any boundary
with the operational properties. No caller outcome is assumed. -/
theorem reader_caller_boundary_same_active {original current : State} {halt : State → Prop}
    (boundary : ReaderCallerBoundary original halt)
    (stack : current.regs .sp=original.regs .sp) : ¬halt current :=
  boundary.active current (by rw [stack]; exact Nat.le_refl _)

/-- Actual non-wrapping CALL/saved-stack frames below the original SP give
activity. Offset and non-wrapping facts remain duties of decoded prefixes. -/
theorem reader_caller_boundary_saved_active {original current : State} {halt : State → Prop}
    {offset : Nat} (boundary : ReaderCallerBoundary original halt)
    (covered : offset≤(original.regs .sp).toNat)
    (stack : current.regs .sp=original.regs .sp-BitVec.ofNat 16 offset) : ¬halt current := by
  apply boundary.active current
  rw [stack]
  have wordBound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_caller_boundary_strict
#print axioms SectorLisp.X86.reader_caller_boundary_exact
#print axioms SectorLisp.X86.reader_caller_boundary_same_active
#print axioms SectorLisp.X86.reader_caller_boundary_saved_active
