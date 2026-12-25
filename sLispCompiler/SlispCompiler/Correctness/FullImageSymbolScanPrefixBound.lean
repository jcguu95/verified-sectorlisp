import SlispCompiler.Correctness.FullImageSymbolScanUniqueness
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- A represented nonempty NUL-delimited initialRecords cannot extend beyond a complete
   scan of the same actual RAM. The initialRecords needs no assumed terminal zero;
   this derives the inequality needed by compiler retained-data contracts.
   Aided by Muse Spark and Codex. -/
theorem fullImage_symbol_scan_prefix_bound {machine : State} {start finish scanFinish : Nat}
    {initialRecords records : List (Nat × List Byte)}
    (chain : initialSymbolChain start initialRecords finish=true)
    (names : ∀ offset name,(offset,name)∈initialRecords → SymbolName machine offset name ∧ name≠[])
    (scan : SymbolScanRep machine start records scanFinish) : finish≤scanFinish := by
  induction initialRecords generalizing start records with
  | nil =>
    have same : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using chain
    have bound := symbol_scan_chain_bound scan.chain
    omega
  | cons record rest ih =>
    rcases record with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using chain
    have named := names offset name List.mem_cons_self
    cases records with
    | nil =>
      have endEq : start=scanFinish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
      have positive : 0<name.length := List.length_pos_iff.mpr named.2
      have nonzero := named.1.nonzero name[0] (List.getElem_mem positive)
      have byte : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=name[0] := by
        simpa only [parsed.1,Nat.add_zero] using named.1.bytes 0 positive
      have zero : machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 start))=0 := by
        simpa only [endEq] using scan.terminal
      exact False.elim (nonzero (byte.symm.trans zero))
    | cons other tail =>
      rcases other with ⟨otherOffset,otherName⟩
      have otherParsed : otherOffset=start ∧ initialSymbolChain (start+otherName.length+1) tail scanFinish=true := by
        simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
      have otherNamed := scan.names otherOffset otherName List.mem_cons_self
      have leftName : SymbolName machine start name := by simpa only [parsed.1] using named.1
      have rightName : SymbolName machine start otherName := by simpa only [otherParsed.1] using otherNamed.1
      have same := fullImage_symbol_name_unique leftName rightName
      subst otherName
      have laterNames : ∀ selected bytes,(selected,bytes)∈rest → SymbolName machine selected bytes ∧ bytes≠[] := by
        intro selected bytes member
        exact names selected bytes (List.mem_cons_of_mem _ member)
      have laterScan : SymbolScanRep machine (start+name.length+1) tail scanFinish :=
        ⟨otherParsed.2,fun selected bytes member => scan.names selected bytes (List.mem_cons_of_mem _ member),scan.terminal,scan.bounded⟩
      exact ih parsed.2 laterNames laterScan
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_symbol_scan_prefix_bound
