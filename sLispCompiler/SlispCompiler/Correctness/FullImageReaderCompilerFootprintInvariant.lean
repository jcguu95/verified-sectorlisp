import SlispCompiler.Correctness.FullImageCompileReaderDataFootprint
import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.AssemblyConcreteNames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144
/- Actual compile guards and source heap validity discharge the prepared-source,
   heap capacity and materialized-cell footprint conditions. Only original
   compiler names before the semantic frontier remain an explicit pure source
   invariant, transported through all evaluator names frames and collection.
   Initial loader-to-name-frontier construction remains a separate duty.
   Aided by Muse Spark and Codex. -/
def FullImageCompilerNameFrontier (image : Image) (input : RuntimeEvalState) : Prop :=
  ∀ offset byte,(offset,byte)∈image.dataBytes → 471≤offset → offset<32768 → offset<input.finish

theorem FullImageCompilerNameFrontier.mono {image : Image} {input output : RuntimeEvalState}
    (frontier : FullImageCompilerNameFrontier image input) (order : input.finish≤output.finish) :
    FullImageCompilerNameFrontier image output := by
  intro offset byte member lower upper
  exact Nat.lt_of_lt_of_le (frontier offset byte member lower upper) order

theorem FullImageCompilerNameFrontier.eval {image : Image} {input output : RuntimeEvalState}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {expression environment result : Ptr} {events : List BiosEvent}
    (frontier : FullImageCompilerNameFrontier image input)
    (meaning : AssemblyConcrete.Eval reader printer input expression environment output result events) :
    FullImageCompilerNameFrontier image output := frontier.mono (eval_name_frame meaning).1

theorem FullImageCompilerNameFrontier.evlis {image : Image} {input output : RuntimeEvalState}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (frontier : FullImageCompilerNameFrontier image input)
    (meaning : AssemblyConcrete.Evlis reader printer input arguments environment output result events) :
    FullImageCompilerNameFrontier image output := frontier.mono (evlis_name_frame meaning).1

theorem FullImageCompilerNameFrontier.evcon {image : Image} {input output : RuntimeEvalState}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (frontier : FullImageCompilerNameFrontier image input)
    (meaning : AssemblyConcrete.Evcon reader printer input clauses environment output result events) :
    FullImageCompilerNameFrontier image output := frontier.mono (evcon_name_frame meaning).1

theorem FullImageCompilerNameFrontier.apply {image : Image} {input output : RuntimeEvalState}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (frontier : FullImageCompilerNameFrontier image input)
    (meaning : AssemblyConcrete.Apply reader printer input function arguments environment output result events) :
    FullImageCompilerNameFrontier image output := frontier.mono (apply_name_frame meaning).1

theorem FullImageCompilerNameFrontier.collect {image : Image} {input : RuntimeEvalState}
    {heap : Heap} {next : Nat} (frontier : FullImageCompilerNameFrontier image input) :
    FullImageCompilerNameFrontier image (runtimeCollect input heap next) := frontier.mono (Nat.le_refl _)

theorem fullCompile_reader_source_retained_data_footprint {text : String} {image : Image} {input : RuntimeEvalState}
    (compiled : Full.compile text=.ok image) (invariant : RuntimeRecursiveInvariant input)
    (staticBound : image.initialHeap.size≤input.eval.data.next)
    (frontier : FullImageCompilerNameFrontier image input) : FullImageReaderRetainedDataFootprint image input := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled;cases compiled
  | ok prepared =>
    rw [preparedResult] at compiled
    have facts := resultSatisfies_of_eq_ok (prepareWithSymbols_facts_satisfies text Full.initialSymbols) preparedResult
    obtain ⟨_,_,_,_,heap,_,_,_⟩ := compileImage_shape compiled
    have capacity : prepared.initialHeap.size<8192 := by
      have bound := compileImage_heapCapacity compiled
      simp only [pointerWord,facts.heapLimit] at bound
      omega
    have sizeBound : prepared.initialHeap.size≤input.eval.data.next := by simpa only [heap] using staticBound
    apply compileImage_reader_retained_data_footprint compiled facts invariant.codeLower ?_ capacity ?_
    · intro offset byte member low
      by_cases pinned : offset<471
      · exact Nat.lt_of_lt_of_le pinned invariant.codeLower
      · apply frontier offset byte ?_ (by omega) low
        rw [compileImage_dataShape compiled]
        simp only [List.mem_append]
        exact Or.inl (Or.inr member)
    · intro address bound
      exact invariant.valid.filled address (Nat.lt_of_lt_of_le bound sizeBound)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.mono
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.eval
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.evlis
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.evcon
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.apply
#print axioms SlispCompiler.Correctness.FullImageCompilerNameFrontier.collect
#print axioms SlispCompiler.Correctness.fullCompile_reader_source_retained_data_footprint
