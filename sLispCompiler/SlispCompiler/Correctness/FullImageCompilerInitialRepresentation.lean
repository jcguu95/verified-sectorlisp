import SlispCompiler.Correctness.FullImageCompilerInitialHeapMemory
import SlispCompiler.Correctness.FullImageSourceFrontier
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000

/- Construct the real loader input from compiler source heap, the complete
   initial namespace, BP=0 and actual pinned NIL fields. InitialImageRep is
   the conclusion, never a supplied successful machine history.
   Aided by Muse Spark and Codex. -/
def compilerInitialRuntimeState (image : Image) (world : BiosWorld)
    (records : List (Nat × List Byte)) (finish : Nat) : AssemblyConcrete.RuntimeEvalState :=
  ⟨⟨⟨imageHeap image,image.initialHeap.size⟩,nilAtomicFields,0,world⟩,records,finish⟩

theorem fullCompile_initial_nil_atomic_fields
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) :
    AtomicFieldsRep nilAtomicFields (loadBiosImage image) image.initialHeap.size := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_chain,_symbols,_original,_written,_data,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have segment : image.layout.segment=0x7c0 := by rw [(compileImage_shape imageResult).1,layout]
  have loaded := loadBiosImage_data image (fullCompile_loaderCertificate compiled).loaderInvariant
  have ds := (loadBiosImage_registers image).2.2.1
  have first : loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 0)=BitVec.ofNat 16 18766 :=
    compiler_loaded_data_word loaded ds segment (by decide)
      (fullCompile_pinned_data_member compiled (offset:=0) (by decide))
      (fullCompile_pinned_data_member compiled (offset:=1) (by decide))
  have second : loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 2)=BitVec.ofNat 16 76 :=
    compiler_loaded_data_word loaded ds segment (by decide)
      (fullCompile_pinned_data_member compiled (offset:=2) (by decide))
      (fullCompile_pinned_data_member compiled (offset:=3) (by decide))
  intro symbol car cdr fields
  by_cases nil : symbol=0
  · subst symbol
    have pair : (Ptr.atom 18766,Ptr.atom 76)=(car,cdr) :=
      Option.some.inj (by simpa only [nilAtomicFields,ite_true] using fields)
    rcases Prod.mk.inj pair with ⟨rfl,rfl⟩
    refine ⟨by decide,⟨by simp [PtrInHeap],by simp [PtrInHeap]⟩,?_⟩
    change loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 0)=BitVec.ofNat 16 18766 ∧
      loadWord (loadBiosImage image) .ds (BitVec.ofNat 16 0+2)=BitVec.ofNat 16 76
    exact ⟨first,second⟩
  · simp [nilAtomicFields,nil] at fields

theorem loadBiosImage_initial_bp (image : Image) : (loadBiosImage image).regs .bp=0 := by
  simp [loadBiosImage,loadImage,setMemory]

theorem fullCompile_initial_image_rep
    {text : String} {image : Image} (compiled : Full.compile text=.ok image) (world : BiosWorld) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      InitialImageRep image semantic (loadBiosImage image) world ∧
      FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧ semantic.eval.atomicFields=nilAtomicFields ∧
      semantic.eval.cache=0 ∧ semantic.finish≤4096 := by
  obtain ⟨table,records,_chain,_symbols,upper,scan,_computed⟩ := fullCompile_initial_symbol_scan compiled
  let semantic := compilerInitialRuntimeState image world
    (initialSymbolRecords++((471,([76,65,77,66,68,65] : List Byte))::records.map compilerNameBytes)) table.next
  have represented : RuntimeEvalRep semantic (loadBiosImage image) :=
    ⟨⟨fullCompile_initial_machine_heap compiled,fullCompile_initial_nil_atomic_fields compiled,
      loadBiosImage_initial_bp image⟩,scan⟩
  have pointers := fullCompile_initialPointers_bounded compiled
  have initial : InitialImageRep image semantic (loadBiosImage image) world :=
    ⟨rfl,rfl,rfl,rfl,represented,pointers.1,pointers.2.1,fullCompile_initial_heap_word_capacity compiled⟩
  exact ⟨semantic,initial,fullCompile_initial_compiler_name_frontier compiled initial,
    initial.source_frontier,rfl,rfl,upper⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_initial_nil_atomic_fields
#print axioms SlispCompiler.Correctness.loadBiosImage_initial_bp
#print axioms SlispCompiler.Correctness.fullCompile_initial_image_rep
