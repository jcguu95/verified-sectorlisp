import SlispCompiler.Correctness.FullImageInternSearchResources
import SectorLisp.X86.SymbolScanRep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
/- Recover the namespace from the saved-frontier projection without changing
   the actual machine. Aided by Muse Spark and Codex. -/
theorem FullImageInternSearchResources.symbols
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {frontier : Word} {limit reserve : Nat}
    (pre : FullImageInternSearchResources image semantic machine frontier limit reserve) :
    SymbolScanRep machine 0 semantic.records semantic.finish := by
  apply symbol_scan_frame pre.projection.representation.runtime.symbols
  intro offset bound;rfl

theorem FullImageInternSearchResources.extra_eq_data
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {frontier : Word} {limit reserve : Nat}
    (pre : FullImageInternSearchResources image semantic machine frontier limit reserve) :
    machine.segments .es=machine.segments .ds :=
  pre.projection.extraSegment.trans pre.projection.dataSegment.symm

theorem fullImage_actual_initial_candidate
    {machine : State} {finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep machine 0 records finish) :
    0=finish ∨ ∃ name,(0,name)∈records := by
  cases records with
  | nil => left;simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
  | cons head rest =>
    rcases head with ⟨offset,name⟩
    have parsed : offset=0 ∧ initialSymbolChain (0+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    right;exact ⟨name,by simp only [parsed.1,List.mem_cons,true_or]⟩

theorem fullImage_source_scratch_count_bound
    {machine : State} {next : Nat} {token : List Byte}
    (represented : ScratchTokenRep machine (32768+4*next) token) : token.length+1<65536 := by
  have bound := represented.bound;omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageInternSearchResources.symbols
#print axioms SlispCompiler.Correctness.FullImageInternSearchResources.extra_eq_data
#print axioms SlispCompiler.Correctness.fullImage_actual_initial_candidate
#print axioms SlispCompiler.Correctness.fullImage_source_scratch_count_bound
