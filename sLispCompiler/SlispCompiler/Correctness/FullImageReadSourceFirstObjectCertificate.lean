/- Original READ source determines its first scan, full object derivation,
   output/ledger and charged allowance; no machine history is an argument.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageApplyReadSourceFirstScanReturn
import SlispCompiler.Correctness.FullImageReaderObjectListOrdinaryInduction
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144

theorem fullImage_read_source_first_object_certificate
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment value : Ptr}
    {events : List BiosEvent}
    (source : RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output value events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) :
    ∃ scan : TokenScanResult, ∃ finalState : AssemblyReader.ReaderState,
    ∃ objectEvents : List BiosEvent, ∃ objectBudget : Nat,
      scanToken (readerInput input).pending [] input.eval.world.keys=some scan ∧
      AssemblyReader.ObjectStack fullImageReaderContext scan.token
        (AssemblyReader.scanState fullImageReaderContext (readerInput input) scan) finalState value objectEvents objectBudget ∧
      output=readerOutput finalState ∧
      events=AssemblyReader.scanEvents fullImageReaderContext (readerInput input) scan++objectEvents ∧
      objectBudget≤reserve ∧ output.finish≤limit := by
  cases source with
  | resolve actual lookup child => rw [kind] at actual;cases actual
  | eq actual fields tailFields => rw [kind] at actual;cases actual
  | cons actual fields tailFields capacity => rw [kind] at actual;cases actual
  | atom actual fields => rw [kind] at actual;cases actual
  | car actual fields object => rw [kind] at actual;cases actual
  | cdr actual fields object => rw [kind] at actual;cases actual
  | read actual fields fits bounds =>
    obtain ⟨budget,certificate,covered⟩ := fits
    cases certificate with
    | realized fetched reader =>
      cases reader with
      | @token st scan finalState result objectEvents objectBudget observed object =>
        have total : objectBudget≤max 16 (policy.readReserve input arguments) := by
          unfold AssemblyReader.readStackBudget at covered
          exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) covered) (Nat.le_max_right _ _)
        exact ⟨scan,_,objectEvents,objectBudget,observed,object,rfl,rfl,total,bounds.within⟩
  | print actual fields fits => rw [kind] at actual;cases actual
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_first_object_certificate
