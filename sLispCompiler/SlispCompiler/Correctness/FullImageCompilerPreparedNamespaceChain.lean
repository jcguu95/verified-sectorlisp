import SlispCompiler.Correctness.FullImageCompilerSourceSymbolChain
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual full preparation and compilation retain the source table produced by
   initial478/LAMBDA interning. Ordered record bounds are derived from that
   source chain, not supplied as a namespace/frontier success oracle.
   Aided by Muse Spark and Codex. -/
theorem compiler_source_symbol_chain_lower {table : SymbolTable}
    (chain : CompilerSourceSymbolChain table) : 478≤table.next := by
  obtain ⟨records,same,tail⟩ := chain
  exact compiler_source_name_chain_lower tail

theorem compiler_source_symbol_record_bound {table : SymbolTable} {offset : Nat} {name : String}
    (chain : CompilerSourceSymbolChain table) (member : (offset,name)∈table.records) :
    offset+name.toUTF8.size+1≤table.next := by
  obtain ⟨records,same,tail⟩ := chain
  have lower := compiler_source_name_chain_lower tail
  rw [same] at member
  rcases List.mem_append.mp member with builtin|later
  · have checked : ((builtinSymbols.filter (fun p => p.1<471)).all
        (fun p => decide (p.1+p.2.toUTF8.size+1≤478)))=true := by decide
    have bounded : offset+name.toUTF8.size+1≤478 :=
      of_decide_eq_true (List.all_eq_true.mp checked (offset,name) builtin)
    omega
  · rcases List.mem_cons.mp later with head|rest
    · cases head
      exact lower
    · exact (compiler_source_name_chain_record tail rest).2

def CompilerImageSourceChain (image : Image) : Prop :=
  ∃ table : SymbolTable,CompilerSourceSymbolChain table ∧ image.symbols=table.records

private theorem compiler_prepare_source_chain_satisfies (program : Program) (root : Ptr) (heap : Array Cell)
    (table : SymbolTable) (chain : CompilerSourceSymbolChain table) (symbols : program.symbols=table.records) :
    ResultSatisfies (Full.prepareCompiledSource program root heap) CompilerImageSourceChain := by
  have native : ResultSatisfies (SlispCompiler.compile program) (fun output => output.symbols=table.records) := by
    rw [←symbols]
    simp only [SlispCompiler.compile,resultSatisfies_bind,resultSatisfies_pure,
      resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]
  simp only [Full.prepareCompiledSource,resultSatisfies_bind,resultSatisfies_pure]
  rw [resultSatisfies_iff]
  intro image compiled
  have exactSymbols := resultSatisfies_of_eq_ok native compiled
  rw [resultSatisfies_iff]
  intro writes written
  exact ⟨table,chain,exactSymbols⟩

private theorem compiler_prepare_datum_chain_satisfies (sexp : Sexp) (initial : SymbolTable)
    (chain : CompilerSourceSymbolChain initial) :
    ResultSatisfies ((Full.datumSource 2048 sexp).run initial >>= fun (datum,table) =>
      (materializeDatum datum).run {} >>= fun (root,build) =>
      Full.prepareCompiledSource {functions:=[],body:=.nil,symbols:=table.records} root build.heap) CompilerImageSourceChain := by
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair produced
  rcases pair with ⟨datum,table⟩
  have preserved := compiler_datum_source_preserves_chain 2048 sexp initial datum table chain produced
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair materialized
  rcases pair with ⟨root,build⟩
  exact compiler_prepare_source_chain_satisfies _ root build.heap table preserved rfl

theorem compiler_prepare_namespace_chain_satisfies (text : String) (initial : SymbolTable)
    (chain : CompilerSourceSymbolChain initial) :
    ResultSatisfies (Full.prepareWithSymbols text initial) CompilerImageSourceChain := by
  simp only [Full.prepareWithSymbols,compiler_prepare_datum_chain_satisfies _ initial chain,
    resultSatisfies_bind,resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]

theorem compiler_prepare_namespace_chain {text : String} {initial : SymbolTable} {prepared : Image}
    (chain : CompilerSourceSymbolChain initial) (success : Full.prepareWithSymbols text initial=.ok prepared) :
    CompilerImageSourceChain prepared := resultSatisfies_of_eq_ok (compiler_prepare_namespace_chain_satisfies text initial chain) success

theorem compiler_image_namespace_chain {prepared image : Image}
    (chain : CompilerImageSourceChain prepared) (success : Full.compileImage prepared=.ok image) :
    CompilerImageSourceChain image := by
  obtain ⟨table,source,records⟩ := chain
  exact ⟨table,source,(compileImage_shape success).2.2.2.2.2.2.2.trans records⟩

theorem fullCompile_original_namespace_chain {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : CompilerImageSourceChain image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;cases compiled
  | ok prepared =>
    rw [preparedResult] at compiled
    exact compiler_image_namespace_chain (compiler_prepare_namespace_chain compiler_source_chain_initial preparedResult) compiled
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_source_symbol_chain_lower
#print axioms SlispCompiler.Correctness.compiler_source_symbol_record_bound
#print axioms SlispCompiler.Correctness.compiler_prepare_namespace_chain_satisfies
#print axioms SlispCompiler.Correctness.compiler_prepare_namespace_chain
#print axioms SlispCompiler.Correctness.compiler_image_namespace_chain
#print axioms SlispCompiler.Correctness.fullCompile_original_namespace_chain
