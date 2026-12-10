import SectorLisp.X86.GcRecursionFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Every byte outside the parent's resources is also outside either child.
The child starts four bytes below the parent and has one fewer depth level;
its scratch interval lies inside the parent's final scratch interval. -/
theorem gc_outside_child {st child : State}
    {initialNext childInitial finalNext childFinal depth childDepth : Nat} {p : Address}
    (sp : (child.regs .sp).toNat + 4 = (st.regs .sp).toNat)
    (levels : childDepth + 1 ≤ depth)
    (stack : 4 * depth ≤ (st.regs .sp).toNat)
    (initial : initialNext ≤ childInitial) (final : childFinal ≤ finalNext)
    (outside : GcOutside st initialNext finalNext depth p) :
    GcOutside child childInitial childFinal childDepth p := by
  unfold GcOutside at outside ⊢
  rcases outside with low | ⟨above, below⟩ | high
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (by omega))

/-- The two PUSH/CALL stores of the car prefix fit inside the parent's stack
interval. An arbitrary outside byte therefore meets the real local frame. -/
theorem gc_outside_enter {st : State} {initialNext finalNext depth : Nat} {p : Address}
    (levels : 0 < depth) (stack : 4 * depth ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat + 1 < 32768)
    (outside : GcOutside st initialNext finalNext depth p) :
    p.toNat < 31744 + ((st.regs .sp).toNat - 4) ∨
      31744 + (st.regs .sp).toNat ≤ p.toNat := by
  unfold GcOutside at outside
  rcases outside with low | ⟨above, below⟩ | high
  · exact Or.inl (by omega)
  · exact Or.inr above
  · exact Or.inr (by omega)

/-- After the car's RET, its parent's continuation starts at parentSP-2.
The continuation's two stores still fit in [parentSP-4,parentSP). -/
theorem gc_outside_cdr {st continuation : State} {initialNext finalNext depth : Nat} {p : Address}
    (sp : (continuation.regs .sp).toNat + 2 = (st.regs .sp).toNat)
    (levels : 0 < depth) (stack : 4 * depth ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat + 1 < 32768)
    (outside : GcOutside st initialNext finalNext depth p) :
    p.toNat < 31744 + ((continuation.regs .sp).toNat - 2) ∨
      31744 + (continuation.regs .sp).toNat + 2 ≤ p.toNat := by
  unfold GcOutside at outside
  rcases outside with low | ⟨above, below⟩ | high
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

/-- The finishing CALL and scratch Cons write lie inside the parent's two
resource intervals. Both sides of each actual local write interval are kept. -/
theorem gc_outside_finish {st finish : State}
    {initialNext allocated finalNext depth : Nat} {p : Address}
    (sp : (finish.regs .sp).toNat + 2 = (st.regs .sp).toNat)
    (frontier : (finish.regs .cx).toNat = 32768 + 4 * allocated)
    (levels : 0 < depth) (stack : 4 * depth ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat + 1 < 32768)
    (initial : initialNext ≤ allocated) (final : allocated + 1 ≤ finalNext)
    (outside : GcOutside st initialNext finalNext depth p) :
    (p.toNat < 31744 + (finish.regs .sp).toNat ∨
      31744 + (finish.regs .sp).toNat + 2 ≤ p.toNat) ∧
    (p.toNat < 31744 + (finish.regs .cx).toNat ∨
      31744 + (finish.regs .cx).toNat + 4 ≤ p.toNat) := by
  unfold GcOutside at outside
  rcases outside with low | ⟨above, below⟩ | high
  · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega), Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_outside_child
#print axioms SectorLisp.X86.gc_outside_enter
#print axioms SectorLisp.X86.gc_outside_cdr
#print axioms SectorLisp.X86.gc_outside_finish
