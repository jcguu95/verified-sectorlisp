import SlispCompiler.Correctness.FullImageGcFreshOwnedEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Every exact source-copy fuel constructs a legal full-image GC event run
with its complete source/architecture owned post. Both child histories and
the actual finish are constructed, and the predecessor hypothesis is closed
by strict fuel induction. No successful machine history is assumed. -/
theorem fullImageGcMachineEventRefines {text : String} {image : Image}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image) :
    FullImageGcMachineEventRefines image environment profiles haltProfile waitProfile := by
  intro fuel
  induction fuel with
  | zero =>
    intro src h mark base next root result before returnIp sourceChildren closed copyRun agree
      entry bx si direction stackBudget heapRoom staticBound platform quiet
    simp [copy] at copyRun
  | succ fuel ih =>
    intro src h mark base next root result before returnIp sourceChildren closed copyRun agree
      entry bx si direction stackBudget heapRoom staticBound platform quiet
    cases root with
    | atom symbol =>
      obtain ⟨final,events,post⟩ := entry.stopped_owned_event_from_quiet profiles haltProfile waitProfile compiled
        copyRun trivial stackBudget heapRoom platform quiet
      exact ⟨final,9,events,post⟩
    | cell a =>
      by_cases old : a < mark
      · obtain ⟨final,events,post⟩ := entry.stopped_owned_event_from_quiet profiles haltProfile waitProfile compiled
          copyRun old stackBudget heapRoom platform quiet
        exact ⟨final,9,events,post⟩
      · cases source : src a with
        | none => simp [copy,old,source] at copyRun
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          exact fullImageGc_fresh_owned_event_from_run profiles haltProfile waitProfile compiled old source copyRun
            sourceChildren closed agree entry bx si direction stackBudget heapRoom staticBound platform quiet ih

end SlispCompiler.Correctness
