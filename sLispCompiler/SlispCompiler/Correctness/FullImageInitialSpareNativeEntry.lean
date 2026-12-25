import SlispCompiler.Correctness.FullImageTerminalNativeEntryBiosExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/- Derive the entire inclusive initial spare namespace directly from ordered
   loader writes and BIOS address separation. Aided by Muse Spark and Codex. -/
theorem fullCompile_initial_spare_byte {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {offset : Nat}
    (compiled : Full.compile text=.ok image)
    (names : FullImageCompilerNameFrontier image semantic)
    (lower : 471≤semantic.finish) (above : semantic.finish≤offset) (upper : offset≤4096) :
    (loadBiosImage image).memory (physical ((loadBiosImage image).segments .ds)
      (BitVec.ofNat 16 offset))=0 := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok
    (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have shape := compileImage_shape imageResult
  have dataSegment : image.layout.segment=0x7c0 := by rw [shape.1,layout]
  have codeSegment : image.executionSegment=0x2000 := by
    simp [Image.executionSegment,shape.2.1]
  have address : physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)=
      BitVec.ofNat 20 (31744+offset) := by
    rw [dataSegment]
    exact physical_ofNat_no_wrap (by decide) (by omega) (by omega)
  have addressNat : (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)).toNat=
      31744+offset := by
    rw [address]
    simp [Nat.mod_eq_of_lt (show 31744+offset<1048576 by omega)]
  have free : physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)∉biosLoaderAddresses := by
    rw [address]
    exact biosLoaderAddresses_free_of_middle (by omega) (by omega)
  have absent : ∀ selected byte,(selected,byte)∈loadImageWrites image →
      selected≠(physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)).toNat := by
    intro selected byte member equal
    rw [addressNat] at equal
    simp only [loadImageWrites,List.mem_append,List.mem_map] at member
    rcases member with source|executable
    · obtain ⟨⟨written,value⟩,inside,same⟩ := source
      have location := congrArg Prod.fst same
      change 16*image.layout.segment+written=selected at location
      rw [dataSegment] at location
      have bound := names written value inside (by omega) (by omega)
      omega
    · obtain ⟨⟨written,value⟩,_inside,same⟩ := executable
      have location := congrArg Prod.fst same
      change 16*image.executionSegment+written=selected at location
      rw [codeSegment] at location
      omega
  rw [(loadBiosImage_registers image).2.2.1]
  exact loadBiosImage_memory_of_no_write image _ free absent

theorem fullCompile_initial_reader_spare {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {world : BiosWorld}
    (compiled : Full.compile text=.ok image)
    (initial : InitialImageRep image semantic (loadBiosImage image) world)
    (upper : semantic.finish≤4096) : ReaderSpareBytes (loadBiosImage image) semantic.finish 4096 := by
  refine ⟨upper,by decide,?_⟩
  intro offset above below
  exact fullCompile_initial_spare_byte compiled (fullCompile_initial_compiler_name_frontier compiled initial)
    (fullCompile_initial_namespace_lower compiled initial) above below

theorem fullCompile_initial_native_entry_exists {text : String} {image : Image} {reserve : Nat}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (floor : 512+(reserve+2)≤32768) (suffix : 4096+1+(reserve+2)≤32768) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      InitialImageRep image semantic (loadBiosImage image) world ∧ RuntimeRecursiveInvariant semantic ∧
      FullImageEvalEntry image semantic (nativeEntryAfterCall image (loadBiosImage image)) 4096 reserve ∧
      SectorLisp.X86.BiosExecution 3 (loadBiosImage image)
        (nativeEntryAfterCall image (loadBiosImage image)) world world [] ∧
      FullImageCompilerNameFrontier image semantic ∧ FullImageSourceFrontier image semantic := by
  obtain ⟨semantic,initial,invariant,names,frontier,fields,_cache,upper⟩ :=
    fullCompile_initial_source_representation compiled world
  have entry := fullCompile_native_entry_initial_representation compiled initial fields
    (fullCompile_initial_reader_spare compiled initial upper) floor suffix
  exact ⟨semantic,initial,invariant,entry.1,entry.2,names,frontier⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_initial_spare_byte
#print axioms SlispCompiler.Correctness.fullCompile_initial_reader_spare
#print axioms SlispCompiler.Correctness.fullCompile_initial_native_entry_exists
