import SlispCompiler.Correctness.FullImageCompilerNamespaceScanChain
import SlispCompiler.Correctness.SymbolBytesInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual successful frontend preparation supplies its real symbol emission,
   with every written offset below the computed contiguous source frontier.
   No semantic record membership or machine-success premise supplies this bound.
   Aided by Muse Spark and Codex. -/
theorem compiler_namespace_records_write_bound (layout : Layout)
    {finish : Nat} (records : List (Nat × String)) (initial : SymbolAcc) {output : SymbolAcc}
    (initialInvariant : SymbolAccInvariant finish initial)
    (bounds : ∀ offset name,(offset,name)∈records → offset+name.toUTF8.toList.length+1≤finish)
    (success : SlispCompiler.writeSymbolRecords layout records initial = .ok output) :
    SymbolAccInvariant finish output := by
  induction records generalizing initial output with
  | nil =>
      simp [SlispCompiler.writeSymbolRecords] at success
      subst output
      exact initialInvariant
  | cons record records ih =>
      rcases record with ⟨offset,name⟩
      rcases initial with ⟨written,offsets⟩
      simp only [SlispCompiler.writeSymbolRecords] at success
      by_cases invalid :
          (name.isEmpty || name.toUTF8.toList.any
            (fun byte => byte == 0 || byte > 127)) = true
      · rw [ite_eq_left invalid] at success
        simp at success
      · rw [ite_eq_right invalid] at success
        by_cases overflow : layout.symbolLimit <
            offset+name.toUTF8.toList.length+1
        · rw [ite_eq_left overflow] at success
          simp at success
        · rw [ite_eq_right overflow] at success
          cases innerEq : SlispCompiler.writeSymbolBytes (name.toUTF8.toList ++ [0])
              (written,offsets,offset) with
          | error failure =>
              rw [innerEq] at success
              change Except.error failure = Except.ok output at success
              cases success
          | ok inner =>
              rcases inner with ⟨nextWritten,nextOffsets,nextIndex⟩
              rw [innerEq] at success
              change SlispCompiler.writeSymbolRecords layout records
                (nextWritten,nextOffsets) = .ok output at success
              apply ih
                (initial := (nextWritten,nextOffsets)) (output := output)
              · apply writeSymbolLoop_invariant
                  (bytes := name.toUTF8.toList ++ [0])
                  (initial := (written,offsets,offset))
                  (output := (nextWritten,nextOffsets,nextIndex))
                  initialInvariant
                · simp only [List.length_append,List.length_singleton]
                  exact bounds offset name List.mem_cons_self
                · exact innerEq
              · intro later bytes member
                exact bounds later bytes (List.mem_cons_of_mem _ member)
              · exact success


theorem compiler_namespace_symbol_writes_bound {table : SymbolTable} {program : Program} {layout : Layout}
    {writes : List (Nat × Byte)} (chain : CompilerSourceSymbolChain table)
    (symbols : program.symbols=table.records) (written : symbolBytes program layout=.ok writes) :
    ∀ offset byte,(offset,byte)∈writes → offset<table.next := by
  rw [symbolBytes_normalForm] at written
  cases result : SlispCompiler.writeSymbolRecords layout program.symbols ([],[]) with
  | error failure => rw [result] at written;cases written
  | ok acc =>
    rw [result] at written
    have equal : acc.1.reverse=writes := Except.ok.inj written
    have bounds : ∀ offset name,(offset,name)∈program.symbols →
        offset+name.toUTF8.toList.length+1≤table.next := by
      intro offset name member
      rw [symbols] at member
      have bound := compiler_source_symbol_record_bound chain member
      have length := compiler_name_byte_length name
      simp only [List.length_map] at length
      omega
    have invariant := compiler_namespace_records_write_bound layout program.symbols ([],[])
      (symbolAccInvariant_empty table.next) bounds result
    intro offset byte member
    rw [←equal,List.mem_reverse] at member
    exact (invariant.2 (offset,byte) member).2

def CompilerPreparedNamespaceEmission (prepared : Image) : Prop :=
  ∃ table : SymbolTable,CompilerSourceSymbolChain table ∧ prepared.symbols=table.records ∧
  ∃ program : Program,∃ writes : List (Nat × Byte),
    program.symbols=table.records ∧ symbolBytes program prepared.layout=.ok writes ∧
    prepared.dataBytes=writes++Full.heapDataBytes 32768 prepared.initialHeap

private theorem compiler_namespace_prepare_source_emission (program : Program) (root : Ptr) (heap : Array Cell)
    (table : SymbolTable) (chain : CompilerSourceSymbolChain table) (symbols : program.symbols=table.records) :
    ResultSatisfies (Full.prepareCompiledSource program root heap) CompilerPreparedNamespaceEmission := by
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
  exact ⟨table,chain,exactSymbols,program,writes,symbols,written,rfl⟩

private theorem compiler_namespace_prepare_datum_emission (sexp : Sexp) (initial : SymbolTable)
    (chain : CompilerSourceSymbolChain initial) :
    ResultSatisfies ((Full.datumSource 2048 sexp).run initial >>= fun (datum,table) =>
      (materializeDatum datum).run {} >>= fun (root,build) =>
      Full.prepareCompiledSource {functions:=[],body:=.nil,symbols:=table.records} root build.heap) CompilerPreparedNamespaceEmission := by
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair produced
  rcases pair with ⟨datum,table⟩
  have preserved := compiler_datum_source_preserves_chain 2048 sexp initial datum table chain produced
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair materialized
  rcases pair with ⟨root,build⟩
  exact compiler_namespace_prepare_source_emission _ root build.heap table preserved rfl

theorem compiler_namespace_prepare_emission_satisfies (text : String) (initial : SymbolTable)
    (chain : CompilerSourceSymbolChain initial) :
    ResultSatisfies (Full.prepareWithSymbols text initial) CompilerPreparedNamespaceEmission := by
  simp only [Full.prepareWithSymbols,compiler_namespace_prepare_datum_emission _ initial chain,
    resultSatisfies_bind,resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]

theorem compiler_namespace_prepare_emission {text : String} {initial : SymbolTable} {prepared : Image}
    (chain : CompilerSourceSymbolChain initial) (success : Full.prepareWithSymbols text initial=.ok prepared) :
    CompilerPreparedNamespaceEmission prepared :=
  resultSatisfies_of_eq_ok (compiler_namespace_prepare_emission_satisfies text initial chain) success

/-- Real full compilation exposes original names, symbol writes, and a computed
frontier that bounds those writes. The loaded RAM terminal is not an assumption
or a conclusion of this pure emission theorem. -/
theorem fullCompile_original_namespace_emission {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ prepared : Image,∃ table : SymbolTable,∃ program : Program,∃ writes : List (Nat × Byte),
      Full.prepareWithSymbols text Full.initialSymbols=.ok prepared ∧
      Full.compileImage prepared=.ok image ∧ CompilerSourceSymbolChain table ∧
      image.symbols=table.records ∧ program.symbols=table.records ∧
      symbolBytes program prepared.layout=.ok writes ∧
      prepared.dataBytes=writes++Full.heapDataBytes 32768 prepared.initialHeap ∧
      (∀ offset byte,(offset,byte)∈writes → offset<table.next) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases result : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [result] at compiled;cases compiled
  | ok prepared =>
    rw [result] at compiled
    obtain ⟨table,chain,symbols,program,writes,original,written,data⟩ :=
      compiler_namespace_prepare_emission compiler_source_chain_initial result
    exact ⟨prepared,table,program,writes,rfl,compiled,chain,
      (compileImage_shape compiled).2.2.2.2.2.2.2.trans symbols,original,written,data,
      compiler_namespace_symbol_writes_bound chain original written⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_namespace_records_write_bound
#print axioms SlispCompiler.Correctness.compiler_namespace_symbol_writes_bound
#print axioms SlispCompiler.Correctness.compiler_namespace_prepare_emission_satisfies
#print axioms SlispCompiler.Correctness.compiler_namespace_prepare_emission
#print axioms SlispCompiler.Correctness.fullCompile_original_namespace_emission
