import SlispCompiler.Correctness.CompilerMaterializedHeapInvariant
import SlispCompiler.Correctness.FullImageCompilerInitialRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Transport the actual materializer's allocation invariant through successful
   source preparation and full compilation. Aided by Muse Spark and Codex. -/
theorem compiler_prepare_source_heap_invariant (program : Program) (root : Ptr)
    (heap : Array Cell) (valid : HeapInvariant (compilerArrayHeap heap) heap.size) :
    ResultSatisfies (Full.prepareCompiledSource program root heap)
      (fun image => HeapInvariant (imageHeap image) image.initialHeap.size) := by
  simp only [Full.prepareCompiledSource,resultSatisfies_bind]
  rw [resultSatisfies_iff]
  intro source _compiled
  rw [resultSatisfies_iff]
  intro writes _written
  exact valid

private theorem compiler_prepare_datum_heap_invariant (sexp : Sexp) (initial : SymbolTable) :
    ResultSatisfies ((Full.datumSource 2048 sexp).run initial >>= fun (datum,table) =>
      (materializeDatum datum).run {} >>= fun (root,build) =>
      Full.prepareCompiledSource {functions:=[],body:=.nil,symbols:=table.records} root build.heap)
      (fun image => HeapInvariant (imageHeap image) image.initialHeap.size) := by
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair _produced
  rcases pair with ⟨datum,table⟩
  rw [resultSatisfies_bind,resultSatisfies_iff]
  intro pair materialized
  rcases pair with ⟨root,build⟩
  have valid := (resultSatisfies_of_eq_ok
    (compiler_materialize_datum_heap datum {} compilerArrayHeap_empty) materialized).1
  exact compiler_prepare_source_heap_invariant _ root build.heap valid

theorem compiler_prepare_heap_invariant_satisfies (text : String) (initial : SymbolTable) :
    ResultSatisfies (Full.prepareWithSymbols text initial)
      (fun image => HeapInvariant (imageHeap image) image.initialHeap.size) := by
  simp only [Full.prepareWithSymbols,compiler_prepare_datum_heap_invariant _ initial,
    resultSatisfies_bind,resultSatisfies_true,resultSatisfies_ite,implies_true,and_true]

theorem fullCompile_initial_heap_invariant {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : HeapInvariant (imageHeap image) image.initialHeap.size := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have valid := resultSatisfies_of_eq_ok
    (compiler_prepare_heap_invariant_satisfies text Full.initialSymbols) preparedResult
  have heap := (compileImage_shape imageResult).2.2.2.2.1
  change HeapInvariant (fun index => image.initialHeap[index]?) image.initialHeap.size
  rw [heap]
  exact valid

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_prepare_source_heap_invariant
#print axioms SlispCompiler.Correctness.compiler_prepare_heap_invariant_satisfies
#print axioms SlispCompiler.Correctness.fullCompile_initial_heap_invariant
