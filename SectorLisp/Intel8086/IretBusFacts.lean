import SectorLisp.Intel8086.IretBus

namespace SectorLisp.Intel8086
namespace IretBus

/-- This successor-module preserves the original145-line IretBus snapshot.
Its statements follow from reachable bus phases rather than assuming the
requested final register values. All declarations remain remote host-unchecked. -/
def poppedSP : Word → Nat → Word
  | sp, 0 => sp
  | sp, count + 1 => poppedSP (sp + 2) count

theorem step_sp_advance {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {beats : List BusAccess.Beat}
    (step : Step platform before beats after) :
    after.arch.regs .sp = before.arch.regs .sp + 2 := by
  cases step <;> rfl

theorem steps_phase_advance {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {count : Nat} {beats : List BusAccess.Beat}
    (steps : Steps platform before count beats after) :
    after.phase.rank = before.phase.rank + count := by
  induction steps with
  | refl frame => simp
  | next head tail ih =>
      have first := step_phase_advance head
      omega

theorem steps_sp_advance {World : Type} {platform : OperandBus.Platform World}
    {before after : Frame World} {count : Nat} {beats : List BusAccess.Beat}
    (steps : Steps platform before count beats after) :
    after.arch.regs .sp = poppedSP (before.arch.regs .sp) count := by
  induction steps with
  | refl frame => rfl
  | next head tail ih =>
      rw [ih, step_sp_advance head]
      rfl

theorem complete_requires_three_pops {World : Type} {platform : OperandBus.Platform World}
    {before : ArchitecturalState} {world : World} {after : Frame World}
    {count : Nat} {beats : List BusAccess.Beat}
    (steps : Steps platform (start before world) count beats after)
    (finished : after.phase = .completed) : count = 3 := by
  have ranks := steps_phase_advance steps
  rw [finished] at ranks
  simpa [start, Phase.rank] using ranks.symm

theorem return_advances_three_stack_words {World : Type}
    {platform : OperandBus.Platform World} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (returned : Return platform before world beats after finalWorld) :
    after.regs .sp = ((before.regs .sp + 2) + 2) + 2 := by
  obtain ⟨frame, count, steps, finished, output, finalOutput⟩ := returned
  have countThree := complete_requires_three_pops steps finished
  have stack := steps_sp_advance steps
  rw [countThree] at stack
  rw [output]
  simpa [start, poppedSP] using stack

theorem return_read_only {World : Type} {platform : OperandBus.Platform World}
    {before after : ArchitecturalState} {world finalWorld : World}
    {beats : List BusAccess.Beat}
    (returned : Return platform before world beats after finalWorld) : ReadOnly beats := by
  obtain ⟨frame, count, steps, finished, output, finalOutput⟩ := returned
  exact steps_read_only steps

end IretBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.IretBus.step_sp_advance
#print axioms SectorLisp.Intel8086.IretBus.steps_phase_advance
#print axioms SectorLisp.Intel8086.IretBus.steps_sp_advance
#print axioms SectorLisp.Intel8086.IretBus.complete_requires_three_pops
#print axioms SectorLisp.Intel8086.IretBus.return_advances_three_stack_words
#print axioms SectorLisp.Intel8086.IretBus.return_read_only
