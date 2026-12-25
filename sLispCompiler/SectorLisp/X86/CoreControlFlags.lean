import SectorLisp.X86.Core

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Every instruction in the established Core layer preserves DF/IF/TF.
Arithmetic may change status flags; this statement does not assert their frame.
External interrupts and BIOS transitions belong to the larger separate model. -/
theorem core_execute_control_flags (instruction : Instruction) (length : Nat) (st : State) :
    (execute instruction length st).flags.direction = st.flags.direction ∧
    (execute instruction length st).flags.interrupt = st.flags.interrupt ∧
    (execute instruction length st).flags.trap = st.flags.trap := by
  by_cases safe : PreservesFlags instruction
  · have equal := execute_flags instruction length st safe
    exact ⟨congrArg (fun flags => flags.direction) equal,
      congrArg (fun flags => flags.interrupt) equal,congrArg (fun flags => flags.trap) equal⟩
  · cases instruction <;> simp [PreservesFlags] at safe
    all_goals exact ⟨rfl,rfl,rfl⟩

/-- Decoding a real successful Core step supplies the control-flag frame. -/
theorem core_step_control_flags {st out : State} (transition : step st = some out) :
    out.flags.direction = st.flags.direction ∧ out.flags.interrupt = st.flags.interrupt ∧
    out.flags.trap = st.flags.trap := by
  cases decoded : decode (fetch st) with
  | none => simp [step,decoded] at transition
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    have equal : execute instruction length st = out :=
      Option.some.inj (by simpa [step,decoded] using transition)
    rw [← equal]
    exact core_execute_control_flags instruction length st

/-- The whole established Core trace, including GC/REP stores, retains the
three control flags for its actual number of decoded instructions. -/
theorem core_steps_control_flags {count : Nat} {st out : State} (run : Steps count st out) :
    out.flags.direction = st.flags.direction ∧ out.flags.interrupt = st.flags.interrupt ∧
    out.flags.trap = st.flags.trap := by
  induction run with
  | zero st => exact ⟨rfl,rfl,rfl⟩
  | succ action tail ih =>
    have first := core_step_control_flags action
    exact ⟨ih.1.trans first.1,ih.2.1.trans first.2.1,ih.2.2.trans first.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.core_execute_control_flags
#print axioms SectorLisp.X86.core_step_control_flags
#print axioms SectorLisp.X86.core_steps_control_flags
