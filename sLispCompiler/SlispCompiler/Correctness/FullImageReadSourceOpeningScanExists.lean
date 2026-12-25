import SlispCompiler.Correctness.FullImageApplyReadSourceFirstScanReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The original READ resource certificate supplies the next GetList scan.
   Preserve normalized recursive pending independently of the raw BP cache.
   Aided by Muse Spark and Codex. -/
theorem fullImage_read_source_opening_scan_exists
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment value : Ptr}
    {events : List BiosEvent} {first : TokenScanResult}
    (source : RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output value events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (observed : scanToken (readerInput input).pending [] input.eval.world.keys=some first)
    (opening : first.token=[40]) :
    ∃ second : TokenScanResult,scanToken first.pending [] first.remaining=some second := by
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
      | token originalScan object =>
        have same := Option.some.inj (originalScan.symm.trans observed)
        cases same
        generalize tokenEq : first.token=token at object opening ⊢
        cases object with
        | atom different nonempty => exact False.elim (different opening)
        | list parsed =>
          cases parsed with
          | nil nextScan closing => exact ⟨_,nextScan⟩
          | cons nextScan nonclosing head tail => exact ⟨_,nextScan⟩
  | print actual fields fits => rw [kind] at actual;cases actual

theorem fullImage_read_source_opening_scan_progress
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment value : Ptr}
    {events : List BiosEvent} {first : TokenScanResult}
    (source : RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output value events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (observed : scanToken (readerInput input).pending [] input.eval.world.keys=some first)
    (opening : first.token=[40]) :
    ∃ second : TokenScanResult,scanToken first.pending [] first.remaining=some second ∧
      0<second.token.length ∧ 1≤second.consumed ∧
      first.consumed+second.consumed≤input.eval.world.keys.length ∧
      second.remaining=input.eval.world.keys.drop (first.consumed+second.consumed) := by
  obtain ⟨second,nextScan⟩ := fullImage_read_source_opening_scan_exists source kind observed opening
  have firstConsumed := scan_token_consumed observed
  have nextConsumed := scan_token_consumed nextScan
  have nextLength : first.remaining.length=input.eval.world.keys.length-first.consumed := by
    rw [firstConsumed.2.2,List.length_drop]
  have suffix : second.remaining=input.eval.world.keys.drop (first.consumed+second.consumed) := by
    rw [nextConsumed.2.2,firstConsumed.2.2,List.drop_drop,Nat.add_comm]
  exact ⟨second,nextScan,scan_token_nonempty nextScan,nextConsumed.1,by omega,suffix⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_opening_scan_exists
#print axioms SlispCompiler.Correctness.fullImage_read_source_opening_scan_progress
