import SlispCompiler.Correctness.FullImageFreshGcOwnedParent

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual full-image recursive GC implementation, by strict fuel
induction. A successful logical copy and explicit entry/resource contracts
construct an actual decoded execution and its entire owned post; no successful
machine history is assumed and the recursive IH is discharged here. -/
theorem fullImageGcMachineRefinesWithFinish
    {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    FullImageGcMachineRefinesWithFinish image := by
  intro fuel
  induction fuel with
  | zero =>
    intro src h mark base next p r st returnIp sourceChildren closed copyRun
      agree entry bx si direction stackBudget heapBound dataBytes heapRoom staticBound
    simp [copy] at copyRun
  | succ fuel ih =>
    intro src h mark base next p r st returnIp sourceChildren closed copyRun
      agree entry bx si direction stackBudget heapBound dataBytes heapRoom staticBound
    cases p with
    | atom symbol =>
      exact fullImageGc_stopped_owned_post compiled copyRun trivial entry
        dataBytes stackBudget heapRoom
    | cell a =>
      by_cases old : a < mark
      · exact fullImageGc_stopped_owned_post compiled copyRun old entry
          dataBytes stackBudget heapRoom
      · cases source : src a with
        | none => simp [copy,old,source] at copyRun
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          exact fullImageGc_fresh_owned_from_run compiled sourceChildren closed
            old source copyRun agree entry dataBytes bx si direction stackBudget
            staticBound heapRoom ih

#print axioms SlispCompiler.Correctness.fullImageGcMachineRefinesWithFinish
end SlispCompiler.Correctness
