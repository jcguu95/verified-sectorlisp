import SectorLisp.Intel8086.OrdinaryActionNextIP
import SectorLisp.Intel8086.FetchCursorPhaseProofs

namespace SectorLisp.Intel8086
namespace OrdinaryCursorRetirement
open FetchInitialCursorAnchor

/-- Fetch may refresh RAM, but current typed fetch/control/consume operations
preserve registers, segment registers, IP and FLAGS. This ties the retirement
branch decision to the SAME pre-state used by the actual typed data Action. -/
def ControlFrame (before after : ArchitecturalState) : Prop :=
  after.regs = before.regs ∧ after.segments = before.segments ∧
  after.ip = before.ip ∧ after.flags = before.flags

private theorem frame_trans {first second third : ArchitecturalState}
    (a : ControlFrame first second) (b : ControlFrame second third) : ControlFrame first third :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

private theorem actual_bus_arch {before after : BusControl.State} {hold : Bool}
    {event : BusControl.Event} {cause : Option InterruptControl.Cause}
    (actual : BusControl.Step before hold event after cause) : after.machine.arch = before.machine.arch := by
  cases actual <;> rfl

private theorem actual_observation_frame {World : Type}
    {before after : RequestObservation.State World} {event : RequestObservation.Event}
    (actual : RequestObservation.Step before event after) :
    ControlFrame before.frame.bus.machine.arch after.frame.bus.machine.arch := by
  cases actual with
  | observed => exact ⟨rfl, rfl, rfl, rfl⟩
  | maximum => exact ⟨rfl, rfl, rfl, rfl⟩
  | minimum => exact ⟨rfl, rfl, rfl, rfl⟩
  | control =>
      have preserved := actual_bus_arch (by assumption)
      exact ⟨congrArg (fun arch => arch.regs) preserved,
        congrArg (fun arch => arch.segments) preserved, congrArg (fun arch => arch.ip) preserved,
        congrArg (fun arch => arch.flags) preserved⟩

theorem actual_read_control_frame {World : Type} {platform : OperandBus.Platform World}
    {first : Bool} {before after : RequestObservation.State World}
    {events : List FetchDecodeStream.Event} {bytes : List Byte}
    (read : FetchDecodeStream.ReadBytes platform first before events bytes after) :
    ControlFrame before.frame.bus.machine.arch after.frame.bus.machine.arch := by
  refine FetchDecodeStream.ReadBytes.rec
    (motive := fun _ before _ _ after _ =>
      ControlFrame before.frame.bus.machine.arch after.frame.bus.machine.arch) ?_ ?_ ?_ ?_ read
  · intro first state
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro first before middle after event events bytes running allowed actual rest ih
    exact frame_trans (actual_observation_frame actual) ih
  · intro first before middle after beats status events bytes actual rest ih
    exact frame_trans (PrefetchBus.fetch_control_frame
      (ActualCycleStatus.fetch_has_actual_prefetch_response actual)) ih
  · intro first before after value tail bytes events running low queueHead rest ih
    exact ih

/-- Queue-flush selection only depends on instruction, actual old registers
and FLAGS, which the real fetch stream preserves. A different consumed RAM
projection does not change conditional-branch or LOOP decisions. -/
theorem actual_flush_decision_frame (instruction : Instruction) (before after : ArchitecturalState)
    (frame : ControlFrame before after) :
    Retirement.needsQueueReset instruction before = Retirement.needsQueueReset instruction after := by
  cases instruction <;> simp [Retirement.needsQueueReset, ControlFlow.loopTaken, frame.1, frame.2.2.2]

/-- Every currently implemented true ordinary Execute retires with aligned
queue cursor, assuming an aligned CURRENT instruction start. Nonflush next-IP
is DERIVED from Action; taken transfers use real canonical reinitialization.
No sequential-IP, target machine, post-cursor or handler-success premise is
accepted. This theorem is about the present completed Action model, not about
completeness of all Intel1979 instruction/physical/global-control semantics. -/
theorem actual_execute_retires_aligned {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {before after : RequestObservation.State World}
    {fetch : List FetchDecodeStream.Event} {events : List RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (actual : FetchInstructionExecution.Execute platform profiles before fetch events beats after)
    (aligned : AtBoundary before.frame.bus.machine) : AtBoundary after.frame.bus.machine := by
  refine @FetchInstructionExecution.Execute.rec World platform profiles before
    (fun (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (beats : List BusAccess.Beat) (after : RequestObservation.State World)
      (_ : FetchInstructionExecution.Execute platform profiles before fetch events beats after) =>
      AtBoundary before.frame.bus.machine → AtBoundary after.frame.bus.machine)
    ?_ fetch events beats after actual aligned
  intro consumed parsed selected dataEvents dataBeats dataEnd arch idle noAck
    consumedIdle consumedNoAck context history action low running finalIdle finalNoAck aligned
  have readFrame := actual_read_control_frame parsed.read
  have sameDecision := actual_flush_decision_frame parsed.decoded.instruction
    before.frame.bus.machine.arch consumed.frame.bus.machine.arch readFrame
  cases flush : Retirement.needsQueueReset parsed.decoded.instruction before.frame.bus.machine.arch with
  | true =>
      let completed : Machine := { dataEnd.frame.bus.machine with arch := arch }
      have reached := FetchCursorPhaseProofs.actual_flush_reanchors parsed.decoded.instruction
        before.frame.bus.machine completed profiles.trapSampling flush
      simpa only [FetchInstructionExecution.retired, ExecutionPhases.retire, completed] using reached
  | false =>
      have nonflush : Retirement.needsQueueReset parsed.decoded.instruction consumed.frame.bus.machine.arch = false :=
        sameDecision.symm.trans flush
      have actualIP := OrdinaryActionNextIP.nonflush_action_next_IP action nonflush
      have nextIP : arch.ip = before.frame.bus.machine.arch.ip + BitVec.ofNat 16 parsed.decoded.length := by
        simpa only [ControlFlow.nextIP, readFrame.2.2.1] using actualIP
      have reached := FetchCursorPhaseProofs.sequential_data_cursor parsed aligned parsed.decoded.rawPrefixes
        history arch nextIP
      simpa [AtBoundary, FromHead, FetchInstructionExecution.retired, ExecutionPhases.retire,
        Retirement.finishData, flush] using reached

/- OPEN: native proof diagnostics, actual data-action/manual correspondence
for every family and undefined-profile policies, illegal/undocumented decode
coverage, REP/WAIT/error and interrupt/IRET global histories, physical T1/Tw/QS.
CS-changing forms require their own legality/flush review; POP CS is rejected
by actual formValid, and the broad MOV-to-CS IR still has documentary debt.
Neither this mathematical model invariant nor its source-only status marks
full ISA/global control/manual page closure or changes formal sealed counts. -/
end OrdinaryCursorRetirement
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.OrdinaryCursorRetirement.actual_read_control_frame
#print axioms SectorLisp.Intel8086.OrdinaryCursorRetirement.actual_flush_decision_frame
#print axioms SectorLisp.Intel8086.OrdinaryCursorRetirement.actual_execute_retires_aligned
