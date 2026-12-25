import SlispCompiler.Correctness.FullImageLoaderUnwrittenMemory
import SlispCompiler.Correctness.FullImageCompilerInitialNameFrontier

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000

/- Successful source emission bounds the exact contiguous namespace frontier.
   The actual loader's unwritten byte at that frontier is the empty record;
   no initial representation or machine-success history supplies the terminal.
   Aided by Muse Spark and Codex. -/
theorem compiler_source_name_chain_finish_upper
    {start finish bound : Nat} {records : List (Nat × String)}
    (chain : CompilerSourceNameChain start records finish) (first : start≤bound)
    (fits : ∀ offset name, (offset,name)∈records → offset+name.toUTF8.size+1≤bound) :
    finish≤bound := by
  induction records generalizing start with
  | nil => change finish=start at chain; omega
  | cons record records ih =>
    rcases record with ⟨offset,name⟩
    rcases chain with ⟨same,tail⟩
    apply ih tail
    · have head := fits offset name List.mem_cons_self
      omega
    · intro later spelling member
      exact fits later spelling (List.mem_cons_of_mem _ member)

theorem compiler_emitted_namespace_finish_upper
    {table : SymbolTable} {program : Program} {layout : Layout} {writes : List (Nat × Byte)}
    (chain : CompilerSourceSymbolChain table) (symbols : program.symbols=table.records)
    (written : symbolBytes program layout=.ok writes) : table.next≤layout.symbolLimit := by
  have fits : ∀ offset name,(offset,name)∈table.records → offset+name.toUTF8.size+1≤layout.symbolLimit := by
    intro offset name member
    obtain ⟨_,_,bound,_,_⟩ := compiler_symbol_writes_record_coverage written (by rw [symbols];exact member)
    have length := compiler_name_byte_length name
    simp only [List.length_map] at length
    omega
  obtain ⟨records,same,tail⟩ := chain
  have lambdaMember : (471,"LAMBDA")∈table.records := by
    rw [same]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have initial : 478≤layout.symbolLimit := fits 471 "LAMBDA" lambdaMember
  exact compiler_source_name_chain_finish_upper tail initial (by
    intro offset name member
    apply fits offset name
    rw [same]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ member)))

theorem fullCompile_initial_namespace_terminal
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    ∃ table : SymbolTable, CompilerSourceSymbolChain table ∧ image.symbols=table.records ∧
      table.next≤4096 ∧
      (loadBiosImage image).memory
        (physical ((loadBiosImage image).segments .ds) (BitVec.ofNat 16 table.next))=0 ∧
      (∀ offset byte,(offset,byte)∈image.dataBytes → 471≤offset → offset<32768 → offset<table.next) := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,chain,symbols,original,written,data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have upper : table.next≤4096 := by
    simpa [layout] using compiler_emitted_namespace_finish_upper chain original written
  have lower := compiler_source_symbol_chain_lower chain
  have computed := compiler_image_data_computed_frontier imageResult chain original written data
  have shape := compileImage_shape imageResult
  have dataSegment : image.layout.segment=0x7c0 := by rw [shape.1,layout]
  have codeSegment : image.executionSegment=0x2000 := by
    simp [Image.executionSegment,shape.2.1]
  have address : physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 table.next)=
      BitVec.ofNat 20 (31744+table.next) := by
    rw [dataSegment]
    exact physical_ofNat_no_wrap (by decide) (by omega) (by omega)
  have addressNat : (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 table.next)).toNat=
      31744+table.next := by rw [address];simp [Nat.mod_eq_of_lt (show 31744+table.next<1048576 by omega)]
  have free : physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 table.next)∉biosLoaderAddresses := by
    rw [address]
    exact biosLoaderAddresses_free_of_middle (by omega) (by omega)
  have absent : ∀ selected byte,(selected,byte)∈loadImageWrites image →
      selected≠(physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 table.next)).toNat := by
    intro selected byte member equal
    rw [addressNat] at equal
    simp only [loadImageWrites,List.mem_append,List.mem_map] at member
    rcases member with source|executable
    · obtain ⟨⟨offset,value⟩,inside,same⟩ := source
      have location := congrArg Prod.fst same
      change 16*image.layout.segment+offset=selected at location
      rw [dataSegment] at location
      have offsetEq : offset=table.next := by omega
      have bound := computed offset value inside (by omega) (by omega)
      omega
    · obtain ⟨⟨offset,value⟩,_inside,same⟩ := executable
      have location := congrArg Prod.fst same
      change 16*image.executionSegment+offset=selected at location
      rw [codeSegment] at location
      omega
  refine ⟨table,chain,symbols,upper,?_,computed⟩
  rw [(loadBiosImage_registers image).2.2.1]
  exact loadBiosImage_memory_of_no_write image _ free absent
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_source_name_chain_finish_upper
#print axioms SlispCompiler.Correctness.compiler_emitted_namespace_finish_upper
#print axioms SlispCompiler.Correctness.fullCompile_initial_namespace_terminal
