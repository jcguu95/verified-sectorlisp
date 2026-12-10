import SectorLisp.Intel8086.MovWordAbort

namespace SectorLisp.Intel8086
namespace MovWordReceipt

open MovWordAbort

def responseBeats : List MovWordAbort.Event → List BusAccess.Beat
  | [] => []
  | .response beat :: events => beat :: responseBeats events
  | .sampled _ :: events | .control _ :: events | .reset _ :: events => responseBeats events

theorem response_cons (event : MovWordAbort.Event) (events : List MovWordAbort.Event) :
    responseBeats (event :: events) = responseBeats [event] ++ responseBeats events := by
  cases event <;> rfl

/-- Actual device history, including the partial odd write and irreversible
RESET-held state. There is no constructor returning from held to completed. -/
inductive Progress {World : Type} (platform : OperandBus.Platform World)
    (target : BusAccess.Target) (value : Word) (world : World) :
    MovWordAbort.Phase → List BusAccess.Beat → World → Prop where
  | initialAligned (even : target.aligned = true) : Progress platform target value world .aligned [] world
  | initialOdd (odd : target.aligned = false) : Progress platform target value world .lowByte [] world
  | afterLow (middle : World) (odd : target.aligned = false)
      (response : platform.bus.step world (.writeByte target (BusAccess.lowByte value)) middle) :
      Progress platform target value world .highByte [.writeByte target (BusAccess.lowByte value)] middle
  | doneAligned (final : World) (even : target.aligned = true)
      (response : platform.bus.step world (.writeAlignedWord target value) final) :
      Progress platform target value world .completed [.writeAlignedWord target value] final
  | doneOdd (middle final : World) (odd : target.aligned = false)
      (first : platform.bus.step world (.writeByte target (BusAccess.lowByte value)) middle)
      (second : platform.bus.step middle (.writeByte target.next (BusAccess.highByte value)) final) :
      Progress platform target value world .completed
        [.writeByte target (BusAccess.lowByte value), .writeByte target.next (BusAccess.highByte value)] final
  | resetHeld {phase : MovWordAbort.Phase} {beats : List BusAccess.Beat} {current : World}
      (previous : Progress platform target value world phase beats current) :
      Progress platform target value world .resetHeld beats current

def Matches {World : Type} (target : BusAccess.Target) (value : Word)
    (state : MovWordAbort.State World) : Prop :=
  MovWordAbort.target state = target ∧ MovWordAbort.value state = value

theorem step_keeps_target_value {World : Type} {platform : OperandBus.Platform World}
    {before after : MovWordAbort.State World} {event : MovWordAbort.Event}
    (step : MovWordAbort.Step platform before event after) :
    MovWordAbort.target after = MovWordAbort.target before ∧
    MovWordAbort.value after = MovWordAbort.value before := by
  have original := MovWordAbort.original_is_frozen step
  have plan := MovWordAbort.plan_is_frozen step
  constructor
  · unfold MovWordAbort.target
    rw [original, plan.1, plan.2.1]
  · unfold MovWordAbort.value
    rw [original, plan.2.2]

/-- The invariant advances using only actual Step responses. No complete
write receipt, future response, Action result or RAM consistency is supplied. -/
theorem step_progress {World : Type} {platform : OperandBus.Platform World}
    {target : BusAccess.Target} {value : Word} {world : World}
    {before after : MovWordAbort.State World} {event : MovWordAbort.Event}
    {beats : List BusAccess.Beat} (step : MovWordAbort.Step platform before event after)
    (matched : Matches target value before)
    (progress : Progress platform target value world before.phase beats before.frame.world) :
    Progress platform target value world after.phase (beats ++ responseBeats [event]) after.frame.world := by
  cases step with
  | sampled inputs active low nextLow =>
      simpa only [responseBeats, List.append_nil, EpochInput.sampleFrame] using progress
  | control event bus active low allowed requests transition =>
      simpa only [responseBeats, List.append_nil] using progress
  | aligned final bus phase low even owner response cycle =>
      rw [phase] at progress
      cases progress
      simp only [responseBeats, List.nil_append, MovWordAbort.afterResponse, matched.1, matched.2]
      apply Progress.doneAligned
      · simpa only [← matched.1] using even
      · simpa only [← matched.1, ← matched.2] using response
  | lowByte middle bus phase low odd owner response cycle =>
      rw [phase] at progress
      cases progress
      simp only [responseBeats, List.nil_append, MovWordAbort.afterResponse, matched.1, matched.2]
      apply Progress.afterLow
      · simpa only [← matched.1] using odd
      · simpa only [← matched.1, ← matched.2] using response
  | highByte final bus phase low odd owner response cycle =>
      rw [phase] at progress
      cases progress with
      | afterLow middle oddFirst first =>
          simp only [responseBeats, List.cons_append, List.nil_append,
            MovWordAbort.afterResponse, matched.1, matched.2]
          apply Progress.doneOdd before.frame.world
          · exact oddFirst
          · exact first
          · simpa only [← matched.1, ← matched.2] using response
  | reset inputs high =>
      simpa only [responseBeats, List.append_nil, MovWordAbort.resetHeld] using Progress.resetHeld progress

theorem steps_progress {World : Type} {platform : OperandBus.Platform World}
    {target : BusAccess.Target} {value : Word} {world : World}
    {before after : MovWordAbort.State World} {events : List MovWordAbort.Event}
    (history : MovWordAbort.Steps platform before events after) {beats : List BusAccess.Beat}
    (matched : Matches target value before)
    (progress : Progress platform target value world before.phase beats before.frame.world) :
    Progress platform target value world after.phase (beats ++ responseBeats events) after.frame.world := by
  revert matched progress
  induction history generalizing beats with
  | refl state =>
      intro matched progress
      simpa only [responseBeats, List.append_nil] using progress
  | next step rest ih =>
      intro matched progress
      have nextProgress := step_progress step matched progress
      have kept := step_keeps_target_value step
      have nextMatched : Matches target value _ :=
        ⟨kept.1.trans matched.1, kept.2.trans matched.2⟩
      have finalProgress := ih nextMatched nextProgress
      rw [response_cons]
      simpa only [List.append_assoc] using finalProgress

theorem start_progress {World : Type} (platform : OperandBus.Platform World)
    (bus : BusControl.State) (world : World) (inputs : Inputs)
    (destination : EA16) (selected : Option Segment) (source : StoreSource) :
    Progress platform (MovWordAbort.target (MovWordAbort.start bus world inputs destination selected source))
      (MovWordAbort.value (MovWordAbort.start bus world inputs destination selected source)) world
      (MovWordAbort.start bus world inputs destination selected source).phase [] world := by
  cases even : (BusAccess.Target.memory (operandAddress bus.machine.arch selected destination)).aligned with
  | false =>
      simp only [MovWordAbort.start, MovWordAbort.target, even, Bool.false_eq_true, if_false]
      exact Progress.initialOdd even
  | true =>
      simp only [MovWordAbort.start, MovWordAbort.target, even, if_true]
      exact Progress.initialAligned even

/-- This is the receipt inversion: completion of a legally started actual
finite trace itself proves the exact observed WordWrite, with no extra write
receipt or expected Action endpoint among the premises. RESET cannot lead to
this completed progress case. No RAM projection assumption is needed. -/
theorem completed_trace_is_word_write {World : Type} (platform : OperandBus.Platform World)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final)
    (completed : final.phase = .completed) :
    BusAccess.WriteWord platform.bus began.frame.world (MovWordAbort.target began)
      (MovWordAbort.value began) (responseBeats events) final.frame.world := by
  have initialProgress : Progress platform (MovWordAbort.target began) (MovWordAbort.value began)
      began.frame.world began.phase [] began.frame.world := by
    cases initial
    exact start_progress _ _ _ _ _ _ _
  have progress := steps_progress history (show Matches _ _ began from ⟨rfl, rfl⟩) initialProgress
  simp only [List.nil_append, completed] at progress
  generalize trace : responseBeats events = observedBeats at progress ⊢
  cases progress <;> first
    | exact BusAccess.WriteWord.aligned _ _ _ _ (by assumption) (by assumption)
    | exact BusAccess.WriteWord.odd _ _ _ _ _ (by assumption) (by assumption) (by assumption)

/- Other instruction families, full register/RAM projection preservation,
full InputControl epoch mapping, and RESET during uncompleted T1/Tw remain
OPEN. This module is source-only pending remote host diagnostics and formal evidence. -/

end MovWordReceipt
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.MovWordReceipt.response_cons
#print axioms SectorLisp.Intel8086.MovWordReceipt.step_keeps_target_value
#print axioms SectorLisp.Intel8086.MovWordReceipt.step_progress
#print axioms SectorLisp.Intel8086.MovWordReceipt.steps_progress
#print axioms SectorLisp.Intel8086.MovWordReceipt.start_progress
#print axioms SectorLisp.Intel8086.MovWordReceipt.completed_trace_is_word_write
