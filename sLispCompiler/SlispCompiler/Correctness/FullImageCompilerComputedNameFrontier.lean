import SlispCompiler.Correctness.FullImageCompilerNamespaceEmission
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Every actual low-region write in a successful complete image is before its
   compiler-computed namespace frontier. Pinned binary, symbols, heap cells and
   boundary data are distinguished by their actual emitted offsets. The missing
   loader bridge is equality of this frontier with the initial semantic scan.
   Aided by Muse Spark and Codex. -/
theorem compiler_image_data_computed_frontier {prepared image : Image} {table : SymbolTable}
    {program : Program} {writes : List (Nat × Byte)}
    (compiled : Full.compileImage prepared=.ok image)
    (chain : CompilerSourceSymbolChain table) (symbols : program.symbols=table.records)
    (written : symbolBytes program prepared.layout=.ok writes)
    (data : prepared.dataBytes=writes++Full.heapDataBytes 32768 prepared.initialHeap) :
    ∀ offset byte,(offset,byte)∈image.dataBytes → 471≤offset → offset<32768 → offset<table.next := by
  intro offset byte member lower upper
  rw [compileImage_dataShape compiled] at member
  simp only [List.mem_append] at member
  rcases member with (pinned|initial)|boundary
  · have bound := byteWriteMap_offset_lt pinned
    simp [Binary.size] at bound
    omega
  · rw [data,List.mem_append] at initial
    rcases initial with name|heap
    · exact compiler_namespace_symbol_writes_bound chain symbols written offset byte name
    · have bound := (heapDataBytes_range heap).1
      omega
  · have bound := (boundaryDataWrites_range boundary).1
    omega

/-- The source compiler, rather than a supplied semantic membership premise,
provides the complete image's computed name frontier. -/
theorem fullCompile_computed_name_frontier {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ table : SymbolTable,CompilerSourceSymbolChain table ∧ image.symbols=table.records ∧
      ∀ offset byte,(offset,byte)∈image.dataBytes → 471≤offset → offset<32768 → offset<table.next := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,chain,symbols,original,written,data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  exact ⟨table,chain,symbols,compiler_image_data_computed_frontier imageResult chain original written data⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_image_data_computed_frontier
#print axioms SlispCompiler.Correctness.fullCompile_computed_name_frontier
