import SlispCompiler.Correctness.FullImageCompilerLoadedSymbolNames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- The full compiler loads unpatched original names in DS data while patched
   executable runtime uses a distinct CS. All31 original binary NUL records
   are derived from actual loaded data; CS=DS is never assumed.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_pinned_data_member {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) {offset : Nat} (bound : offset<471) :
    (offset,BitVec.ofNat 8 (binaryByte offset))∈image.dataBytes := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,rest⟩ :=
    fullCompile_original_namespace_emission compiled
  rw [compileImage_dataShape imageResult]
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  simp only [indexedByteWrites,List.mem_map]
  refine ⟨(binaryByte offset,offset),?_,rfl⟩
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  have original : offset<Binary.bytes.length := by rw [Binary.size];omega
  simp [binaryByte,bound,List.getElem?_eq_getElem original]

theorem fullCompile_loadBiosImage_pinned_data {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    ∀ offset,offset<471 →
      (loadBiosImage image).memory
        (physical ((loadBiosImage image).segments .ds) (BitVec.ofNat 16 offset))=
      BitVec.ofNat 8 (binaryByte offset) := by
  intro offset bound
  rw [(loadBiosImage_registers image).2.2.1]
  exact loadBiosImage_data image (fullCompile_loaderCertificate compiled).loaderInvariant
    offset _ (fullCompile_pinned_data_member compiled bound)

private theorem compiler_pinned_data_name {machine : State} {offset : Nat} {name : List Byte}
    (view : ∀ i,i<471 → machine.memory (physical (machine.segments .ds) (BitVec.ofNat 16 i))=BitVec.ofNat 8 (binaryByte i))
    (inside : offset+name.length<471) (nonzero : ∀ byte∈name,byte≠0)
    (bytes : ∀ i : Fin name.length,binaryByte (offset+i.val)=name[i.val].toNat)
    (nul : binaryByte (offset+name.length)=0) : SymbolName machine offset name := by
  refine ⟨by omega,nonzero,?_,?_⟩
  · intro i bound
    rw [view _ (by omega),bytes ⟨i,bound⟩]
    simp
  · rw [view _ inside,nul]
    rfl

theorem fullCompile_loadBiosImage_initial_symbol_name {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (symbol : InitialSymbol) :
    SymbolName (loadBiosImage image) (initialSymbolOffset symbol) (initialSymbolName symbol) := by
  have view := fullCompile_loadBiosImage_pinned_data compiled
  cases symbol <;> exact compiler_pinned_data_name view (by decide) (by decide) (by decide) (by decide)

theorem fullCompile_loadBiosImage_initial_record_name {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) {offset : Nat} {name : List Byte}
    (member : (offset,name)∈initialSymbolRecords) :
    SymbolName (loadBiosImage image) offset name ∧ name≠[] := by
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp member
  have offsetEq := congrArg Prod.fst same
  have nameEq := congrArg Prod.snd same
  change initialSymbolOffset symbol=offset at offsetEq
  change initialSymbolName symbol=name at nameEq
  rw [←offsetEq,←nameEq]
  refine ⟨fullCompile_loadBiosImage_initial_symbol_name compiled symbol,?_⟩
  cases symbol <;> decide
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_pinned_data_member
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_pinned_data
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_initial_symbol_name
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_initial_record_name
