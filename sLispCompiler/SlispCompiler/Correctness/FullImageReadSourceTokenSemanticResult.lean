import SlispCompiler.Correctness.FullImageReadSourceResourceBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Recover the original READ result, complete semantic state and observations
   from its finite source certificate; no machine history is assumed.
   Aided by Muse Spark and Codex. -/
theorem fullImage_read_source_token_semantic_result
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {scan : TokenScanResult}
    (source : RuntimeApplyResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (observed : scanToken (readerInput input).pending [] input.eval.world.keys=some scan)
    (nonopening : scan.token≠[40]) :
    output=readerOutput (AssemblyReader.internState
      (AssemblyReader.scanState readerMachineContext (readerInput input) scan) scan.token) ∧
    result=.atom (internName scan.token input.records input.finish).symbol ∧
    events=AssemblyReader.scanEvents readerMachineContext (readerInput input) scan ∧
    output.finish=(internName scan.token input.records input.finish).finish ∧ output.finish≤limit := by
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
        generalize tokenEq : scan.token = token at object nonopening ⊢
        cases object with
        | atom different nonempty =>
          exact ⟨rfl,rfl,List.append_nil _,rfl,bounds.within⟩
        | list listCertificate => exact False.elim (nonopening rfl)
  | print actual fields fits => rw [kind] at actual;cases actual
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_source_token_semantic_result
