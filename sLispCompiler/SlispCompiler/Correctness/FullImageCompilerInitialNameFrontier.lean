import SlispCompiler.Correctness.FullImageCompilerLoadedPinnedNames
import SlispCompiler.Correctness.FullImageCompilerComputedNameFrontier
import SlispCompiler.Correctness.FullImageSymbolScanPrefixBound
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Actual loader RAM contains all31 original records, LAMBDA and every actual
   source record. The same initial semantic scan cannot stop before this
   contiguous nonempty prefix. Thus successful compilation and InitialImageRep
   discharge the original name-frontier premise without membership or machine
   history oracles. Exact terminal equality is stronger than the required bound.
   Aided by Muse Spark and Codex. -/
theorem compiler_loadBiosImage_namespace_record_names {text : String} {image : Image}
    {table : SymbolTable} {records : List (Nat × String)}
    (compiled : Full.compile text=.ok image) (symbols : image.symbols=table.records)
    (tableEq : table.records=(builtinSymbols.filter (fun p => p.1<471))++((471,"LAMBDA")::records)) :
    ∀ offset name,(offset,name)∈
      (initialSymbolRecords++((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes)) →
      SymbolName (loadBiosImage image) offset name ∧ name≠[] := by
  intro offset name member
  rcases List.mem_append.mp member with pinned|source
  · exact fullCompile_loadBiosImage_initial_record_name compiled pinned
  · rcases List.mem_cons.mp source with head|later
    · cases head
      have member : (471,"LAMBDA")∈image.symbols := by
        rw [symbols,tableEq]
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      have bytes : "LAMBDA".toUTF8.toList.map UInt8.toBitVec=([76,65,77,66,68,65] : List Byte) := by
        unfold ByteArray.toList
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_left (by decide)]
        rw [ByteArray.toList.loop.eq_1,ite_eq_right (by decide)]
        decide
      simpa only [bytes] using fullCompile_loadBiosImage_source_symbol_name compiled member
    · obtain ⟨record,member,same⟩ := List.mem_map.mp later
      rcases record with ⟨selected,spelling⟩
      have offsetEq := congrArg Prod.fst same
      have nameEq := congrArg Prod.snd same
      change selected=offset at offsetEq
      change spelling.toUTF8.toList.map UInt8.toBitVec=name at nameEq
      rw [←offsetEq,←nameEq]
      apply fullCompile_loadBiosImage_source_symbol_name compiled
      rw [symbols,tableEq]
      exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ member))

/-- The actual full compiler and exact initial loader representation discharge
all source-name coverage required by arbitrary subsequent READ/GC. -/
theorem fullCompile_initial_compiler_name_frontier {text : String} {image : Image}
    {input : RuntimeEvalState} {machine : State} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) (initial : InitialImageRep image input machine world) :
    FullImageCompilerNameFrontier image input := by
  obtain ⟨table,chain,symbols,computed⟩ := fullCompile_computed_name_frontier compiled
  obtain ⟨records,tableEq,structural⟩ := compiler_initial_namespace_scan_chain chain
  have names := compiler_loadBiosImage_namespace_record_names compiled symbols tableEq
  have scan : SymbolScanRep (loadBiosImage image) 0 input.records input.finish := by
    rw [←initial.loaded]
    exact initial.represented.symbols
  have bound := fullImage_symbol_scan_prefix_bound structural names scan
  intro offset byte member lower upper
  exact Nat.lt_of_lt_of_le (computed offset byte member lower upper) bound

/-- Original source validity and InitialImageRep now supply the retained-data
footprint directly; compiler/source name frontier is no longer an input. -/
theorem fullCompile_initial_reader_retained_data_footprint {text : String} {image : Image}
    {input : RuntimeEvalState} {machine : State} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) (initial : InitialImageRep image input machine world)
    (valid : RuntimeRecursiveInvariant input) : FullImageReaderRetainedDataFootprint image input := by
  apply fullCompile_reader_source_retained_data_footprint compiled valid
  · rw [initial.frontier]
    exact Nat.le_refl _
  · exact fullCompile_initial_compiler_name_frontier compiled initial
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_loadBiosImage_namespace_record_names
#print axioms SlispCompiler.Correctness.fullCompile_initial_compiler_name_frontier
#print axioms SlispCompiler.Correctness.fullCompile_initial_reader_retained_data_footprint
