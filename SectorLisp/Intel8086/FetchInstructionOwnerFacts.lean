import SectorLisp.Intel8086.FetchInstructionExecution

namespace SectorLisp.Intel8086
namespace FetchInstructionOwnerFacts

theorem retirement_preserves_actual_final_owner {World : Type}
    (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (FetchInstructionExecution.retired profiles instruction original dataEnd arch).frame.bus.machine.busOwner =
      dataEnd.frame.bus.machine.busOwner := by
  simp [FetchInstructionExecution.retired, ExecutionPhases.retire,
    Retirement.finishData, Prefetch.reinitialize]
  split <;> rfl

theorem fetch_view_does_not_reconstruct_machine_or_inputs {World : Type}
    (before : RequestObservation.State World) :
    (FetchInstructionExecution.forFetch before).frame.bus = before.frame.bus ∧
    (FetchInstructionExecution.forFetch before).frame.world = before.frame.world ∧
    (FetchInstructionExecution.forFetch before).inputs = before.inputs ∧
    (FetchInstructionExecution.forFetch before).awaiting = before.awaiting := ⟨rfl, rfl, rfl, rfl⟩

/- Source-only companion. These are actual frame/retirement facts, not an
assertion that all machine initial conditions are reachable. QueueHistory
proves byte provenance through real stream/execution, while global initial
control/RESET preconditions and physical clocks remain separate obligations. -/

end FetchInstructionOwnerFacts
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FetchInstructionOwnerFacts.retirement_preserves_actual_final_owner
#print axioms SectorLisp.Intel8086.FetchInstructionOwnerFacts.fetch_view_does_not_reconstruct_machine_or_inputs
