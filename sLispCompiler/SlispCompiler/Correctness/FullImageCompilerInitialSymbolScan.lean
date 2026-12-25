import SlispCompiler.Correctness.FullImageCompilerInitialNamespaceTerminal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The complete original RAM namespace, including all31 pinned names,
   LAMBDA, actual source records and its exact empty terminal, is constructed
   from successful compilation and the actual loader. InitialImageRep is
   not a premise. Aided by Muse Spark and Codex. -/
theorem fullCompile_initial_symbol_scan
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    ∃ table : SymbolTable, ∃ records : List (Nat × String),
      CompilerSourceSymbolChain table ∧ image.symbols=table.records ∧
      table.next≤4096 ∧
      SymbolScanRep (loadBiosImage image) 0
        (initialSymbolRecords++((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes)) table.next ∧
      (∀ offset byte,(offset,byte)∈image.dataBytes → 471≤offset → offset<32768 → offset<table.next) := by
  obtain ⟨table,chain,symbols,upper,terminal,computed⟩ := fullCompile_initial_namespace_terminal compiled
  obtain ⟨records,tableEq,structural⟩ := compiler_initial_namespace_scan_chain chain
  exact ⟨table,records,chain,symbols,upper,⟨structural,
    compiler_loadBiosImage_namespace_record_names compiled symbols tableEq,terminal,by omega⟩,computed⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_initial_symbol_scan
