import SlispCompiler.Correctness.FullImageCompilerInitialHeapInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Discharge the initial recursive invariant from real source allocation and
   loader names, never from a successful execution. Aided by Muse Spark and Codex. -/
theorem fullCompile_initial_namespace_lower {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) (initial : InitialImageRep image semantic machine world) :
    471≤semantic.finish := by
  have scan : SymbolScanRep (loadBiosImage image) 0 semantic.records semantic.finish := by
    rw [←initial.loaded]
    exact initial.represented.symbols
  exact fullImage_symbol_scan_prefix_bound initial_symbol_chain_exact
    (fun _ _ member => fullCompile_loadBiosImage_initial_record_name compiled member) scan

theorem fullCompile_initial_recursive_invariant {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) (initial : InitialImageRep image semantic machine world)
    (fields : semantic.eval.atomicFields=nilAtomicFields) : RuntimeRecursiveInvariant semantic := by
  have lower := fullCompile_initial_namespace_lower compiled initial
  refine ⟨?_,lower,?_⟩
  · change HeapInvariant semantic.eval.data.heap semantic.eval.data.next
    rw [initial.heap,initial.frontier]
    exact fullCompile_initial_heap_invariant compiled
  · intro symbol car cdr found
    rw [fields] at found
    by_cases nil : symbol=0
    · subst symbol
      omega
    · simp [nilAtomicFields,nil] at found

theorem fullCompile_initial_source_representation {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      InitialImageRep image semantic (loadBiosImage image) world ∧
      RuntimeRecursiveInvariant semantic ∧ FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧ semantic.eval.atomicFields=nilAtomicFields ∧
      semantic.eval.cache=0 ∧ semantic.finish≤4096 := by
  obtain ⟨semantic,initial,names,frontier,fields,cache,upper⟩ := fullCompile_initial_image_rep compiled world
  exact ⟨semantic,initial,fullCompile_initial_recursive_invariant compiled initial fields,
    names,frontier,fields,cache,upper⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_initial_namespace_lower
#print axioms SlispCompiler.Correctness.fullCompile_initial_recursive_invariant
#print axioms SlispCompiler.Correctness.fullCompile_initial_source_representation
