import SectorLisp.AssemblyReadResources

namespace SectorLisp.AssemblyReader

/-- The explicit local resource inequalities required by the existing actual
READ/GetList scanner prefixes. Firmware and initial representation are separate. -/
structure ReaderScanResources (reader : ReaderState) (sp : Nat) : Prop where
  lower : 522≤sp
  upper : sp+1<32768
  fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<sp-10
  table : reader.finish<sp-10
  scratch : 32768+4*reader.eval.data.next+reader.eval.world.keys.length+1<65536

/-- Final semantic heap/table budgets imply all initial scanner resource
premises. Monotonicity is supplied by the semantic reader frame, not by an
assumed successful machine execution or a post-scan memory state. -/
theorem reader_budget_scan_resources {reader output : ReaderState} {sp budget : Nat}
    (heap : reader.eval.data.next≤output.eval.data.next) (names : reader.finish≤output.finish)
    (resources : ReaderResources reader output sp budget) (allowance : 10≤budget) :
    ReaderScanResources reader sp := by
  have room := resources.stackRoom
  have table := resources.table
  refine ⟨by omega,resources.stackUpper,?_,by omega,
    reader_scratch_budget_between (stage := reader) heap (Nat.le_refl _) resources.scratch⟩
  intro symbol car cdr defined
  have below := resources.fields symbol car cdr defined
  omega

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_budget_scan_resources
