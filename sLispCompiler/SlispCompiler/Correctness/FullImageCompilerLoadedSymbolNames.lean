import SlispCompiler.Correctness.FullImageCompilerSymbolByteCoverage
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual successful symbol emission and actual loaded data provide every
   source name's RAM bytes and NUL, without assuming semantic membership.
   Aided by Muse Spark and Codex. -/
theorem compiler_symbol_writes_record_coverage {program : Program} {layout : Layout}
    {writes : List (Nat × Byte)} (written : symbolBytes program layout=.ok writes)
    {offset : Nat} {name : String} (member : (offset,name)∈program.symbols) :
    name.isEmpty=false ∧ (∀ byte∈name.toUTF8.toList,byte≠0 ∧ byte≤127) ∧
    offset+name.toUTF8.toList.length+1≤layout.symbolLimit ∧
    (∀ i (inside : i<name.toUTF8.toList.length),(offset+i,(name.toUTF8.toList[i]).toBitVec)∈writes) ∧
    (offset+name.toUTF8.toList.length,(0 : Byte))∈writes := by
  rw [symbolBytes_normalForm] at written
  cases result : SlispCompiler.writeSymbolRecords layout program.symbols ([],[]) with
  | error failure => rw [result] at written;cases written
  | ok acc =>
    rw [result] at written
    have same : acc.1.reverse=writes := Except.ok.inj written
    obtain ⟨empty,valid,bound,bytes,nul⟩ := (compiler_symbol_records_coverage layout program.symbols ([],[]) result).2 offset name member
    refine ⟨empty,valid,bound,?_,?_⟩
    · intro i inside
      rw [←same,List.mem_reverse]
      exact bytes i inside
    · rw [←same,List.mem_reverse]
      exact nul

theorem compiler_data_symbol_name {image : Image} {machine : State} {program : Program}
    {layout : Layout} {writes : List (Nat × Byte)} {offset : Nat} {name : String}
    (loaded : DataBytesLoaded image machine)
    (ds : machine.segments .ds=BitVec.ofNat 16 image.layout.segment)
    (limit : layout.symbolLimit≤32768) (written : symbolBytes program layout=.ok writes)
    (member : (offset,name)∈program.symbols)
    (retained : ∀ write,write∈writes → write∈image.dataBytes) :
    SymbolName machine offset (name.toUTF8.toList.map UInt8.toBitVec) ∧
      name.toUTF8.toList.map UInt8.toBitVec≠[] := by
  obtain ⟨empty,valid,bound,bytes,nul⟩ := compiler_symbol_writes_record_coverage written member
  have length := compiler_name_byte_length name
  have positive : 0<name.toUTF8.size := by
    by_cases yes : 0<name.toUTF8.size
    · exact yes
    · have zero : name.toUTF8.size=0 := by omega
      have contradiction : name.isEmpty=true := by
        change (name.toUTF8.size==0)=true
        rw [zero]
        rfl
      rw [contradiction] at empty
      cases empty
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [List.length_map]
    omega
  · intro byte member
    obtain ⟨original,inside,same⟩ := List.mem_map.mp member
    intro zero
    apply (valid original inside).1
    apply UInt8.eq_of_toBitVec_eq
    simpa [same] using zero
  · intro i inside
    have originalBound : i<name.toUTF8.toList.length := by simpa only [List.length_map] using inside
    rw [ds,List.getElem_map]
    exact loaded _ _ (retained _ (bytes i originalBound))
  · simp only [List.length_map]
    rw [ds]
    exact loaded _ _ (retained _ nul)
  · intro nil
    have zeroLength := congrArg List.length nil
    simp only [List.length_nil,length] at zeroLength
    omega

private theorem compiler_prepare_source_layout_satisfies (program : Program) (root : Ptr) (heap : Array Cell) :
    ResultSatisfies (Full.prepareCompiledSource program root heap) (fun image => image.layout=({} : Layout)) := by
  simp only [Full.prepareCompiledSource,resultSatisfies_bind,resultSatisfies_pure]
  rw [resultSatisfies_iff]
  intro source compiled
  rw [resultSatisfies_iff]
  intro writes written
  exact compile_layout compiled

theorem compiler_prepare_default_layout_satisfies (text : String) (initial : SymbolTable) :
    ResultSatisfies (Full.prepareWithSymbols text initial) (fun image => image.layout=({} : Layout)) := by
  simp only [Full.prepareWithSymbols,resultSatisfies_bind,resultSatisfies_true,resultSatisfies_ite,
    compiler_prepare_source_layout_satisfies,implies_true,and_true]

/-- Every original source symbol is represented at its exact offset in the
actual loadBiosImage RAM, with nonempty NUL name; no source-to-semantic name
membership or initial RAM oracle is supplied. -/
theorem fullCompile_loadBiosImage_source_symbol_name {text : String} {image : Image}
    {offset : Nat} {name : String} (compiled : Full.compile text=.ok image)
    (member : (offset,name)∈image.symbols) :
    SymbolName (loadBiosImage image) offset (name.toUTF8.toList.map UInt8.toBitVec) ∧
      name.toUTF8.toList.map UInt8.toBitVec≠[] := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,chain,symbols,original,written,data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have loaded := loadBiosImage_data image (fullCompile_loaderCertificate compiled).loaderInvariant
  apply compiler_data_symbol_name loaded (loadBiosImage_registers image).2.2.1 (by simp [layout]) written
  · rw [original,←symbols]
    exact member
  · intro write member
    rw [compileImage_dataShape imageResult,data]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (Or.inl member))
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_symbol_writes_record_coverage
#print axioms SlispCompiler.Correctness.compiler_data_symbol_name
#print axioms SlispCompiler.Correctness.compiler_prepare_default_layout_satisfies
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_source_symbol_name
