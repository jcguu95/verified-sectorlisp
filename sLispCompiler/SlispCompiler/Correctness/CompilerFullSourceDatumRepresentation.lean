import SlispCompiler.Correctness.CompilerMaterializedDatumRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Exact successful text-to-datum provenance and its actual initial heap.
   PROGRAM expansion and case-sensitive tokenization remain explicit.
   Aided by Muse Spark and Codex. -/
def CompilerTextDatum (text : String) (initial : SymbolTable) (datum : Datum) : Prop :=
  ∃ tokens sexp rest expanded table,
    Full.tokenizeSource text=.ok tokens ∧
    parseOne (tokens.length+1) tokens=.ok (sexp,rest) ∧ rest.isEmpty=true ∧
    Full.canonical sexp=.ok expanded ∧
    (Full.datumSource 2048 expanded).run initial=.ok (datum,table)

theorem compiler_prepare_datum_value (program : Program) (datum : Datum) (root : Ptr) (heap : Array Cell)
    (value : Represents (compilerArrayHeap heap) root (compilerDatumValue datum)) :
    ResultSatisfies (Full.prepareCompiledSource program root heap) (fun image =>
      Represents (imageHeap image) image.sourceRoot (compilerDatumValue datum)) := by
  simp only [Full.prepareCompiledSource,resultSatisfies_bind]
  rw [resultSatisfies_iff]
  intro source _compiled
  rw [resultSatisfies_iff]
  intro writes _written
  exact value

theorem compiler_prepare_text_datum_representation (text : String) (initial : SymbolTable) :
    ResultSatisfies (Full.prepareWithSymbols text initial) (fun image =>
      ∃ datum,CompilerTextDatum text initial datum ∧
        Represents (imageHeap image) image.sourceRoot (compilerDatumValue datum)) := by
  simp only [Full.prepareWithSymbols,resultSatisfies_bind]
  rw [resultSatisfies_iff]
  intro tokens tokenized
  rw [resultSatisfies_iff]
  rintro ⟨sexp,rest⟩ parsed
  cases empty : rest.isEmpty with
  | false => change True; trivial
  | true =>
    change ResultSatisfies (Full.canonical sexp >>= fun expanded =>
      (Full.datumSource 2048 expanded).run initial >>= fun produced =>
      (materializeDatum produced.1).run {} >>= fun built =>
      Full.prepareCompiledSource {functions:=[],body:=.nil,symbols:=produced.2.records} built.1 built.2.heap) _
    rw [resultSatisfies_bind,resultSatisfies_iff]
    intro expanded canonical
    rw [resultSatisfies_bind,resultSatisfies_iff]
    rintro ⟨datum,table⟩ produced
    rw [resultSatisfies_bind,resultSatisfies_iff]
    rintro ⟨root,build⟩ materialized
    rw [resultSatisfies_iff]
    intro image prepared
    have value : Represents (imageHeap image) image.sourceRoot (compilerDatumValue datum) :=
      resultSatisfies_of_eq_ok (output:=image)
        (compiler_prepare_datum_value {functions:=[],body:=.nil,symbols:=table.records} datum root build.heap
          (compiler_materialized_datum_value materialized)) prepared
    exact ⟨datum,⟨tokens,sexp,rest,expanded,table,tokenized,parsed,empty,canonical,produced⟩,value⟩

theorem fullCompile_text_datum_representation {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∃ datum,CompilerTextDatum text Full.initialSymbols datum ∧
      Represents (imageHeap image) image.sourceRoot (compilerDatumValue datum) := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; cases compiled
  | ok prepared =>
    rw [preparedResult] at compiled
    obtain ⟨datum,source,value⟩ := resultSatisfies_of_eq_ok
      (compiler_prepare_text_datum_representation text Full.initialSymbols) preparedResult
    have shape := compileImage_shape compiled
    refine ⟨datum,source,?_⟩
    change Represents (compilerArrayHeap image.initialHeap) image.sourceRoot _
    rw [shape.2.2.2.2.1,shape.2.2.2.2.2.2.1]
    exact value
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_prepare_datum_value
#print axioms SlispCompiler.Correctness.compiler_prepare_text_datum_representation
#print axioms SlispCompiler.Correctness.fullCompile_text_datum_representation
