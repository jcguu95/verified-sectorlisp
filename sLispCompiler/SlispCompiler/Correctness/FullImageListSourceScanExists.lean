import SlispCompiler.Correctness.FullImageReadSourceOpeningScanExists
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- Original ListStack supplies its actual finite scan, including metadata.
   No machine-success or per-iteration oracle. Aided by Muse Spark and Codex. -/
theorem fullImage_list_stack_scan_exists {context : AssemblyReader.ReaderContext}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack context source finalState value events budget) :
    ∃ result : TokenScanResult,scanToken source.pending [] source.eval.world.keys=some result := by
  cases certificate with
  | nil observed closing => exact ⟨_,observed⟩
  | cons observed nonclosing head tail => exact ⟨_,observed⟩
theorem fullImage_list_stack_scan_progress {context : AssemblyReader.ReaderContext}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack context source finalState value events budget) :
    ∃ result : TokenScanResult,scanToken source.pending [] source.eval.world.keys=some result ∧
      0<result.token.length ∧ 1≤result.consumed ∧ result.consumed≤source.eval.world.keys.length ∧
      result.remaining=source.eval.world.keys.drop result.consumed := by
  obtain ⟨result,observed⟩ := fullImage_list_stack_scan_exists certificate
  have consumed := scan_token_consumed observed
  exact ⟨result,observed,scan_token_nonempty observed,consumed.1,consumed.2.1,consumed.2.2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_list_stack_scan_exists
#print axioms SlispCompiler.Correctness.fullImage_list_stack_scan_progress
