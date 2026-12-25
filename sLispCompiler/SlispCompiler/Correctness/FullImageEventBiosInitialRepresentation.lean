import SlispCompiler.Correctness.FullImageEventBiosImageFrame
import SlispCompiler.Correctness.FullImageCompilerInitialRecursiveInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- The new explicit loader has its own exact initial-state equation; the old
   loader contract is retained. Aided by Muse Spark and Codex. -/
structure EventBiosInitialImageRep (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (machine : State) (world : BiosWorld) : Prop where
  loaded : machine=loadEventBiosImage image world
  heap : semantic.eval.data.heap=imageHeap image
  frontier : semantic.eval.data.next=image.initialHeap.size
  externalWorld : semantic.eval.world=world
  represented : RuntimeEvalRep semantic machine
  rootBound : PtrInHeap image.initialHeap.size image.sourceRoot
  environmentBound : PtrInHeap image.initialHeap.size image.initialEnvironment
  capacity : image.initialHeap.size<8192

theorem loadEventBiosImage_boot_loadWord {image : Image} (world : BiosWorld)
    (ds : (loadBiosImage image).segments .ds=0x7c0) (offset : Word) :
    loadWord (loadEventBiosImage image world) .ds offset=loadWord (loadBiosImage image) .ds offset := by
  change read16 (fullImageEventBiosMemory (loadBiosImage image).memory world)
    (physical ((loadBiosImage image).segments .ds) offset)=_
  change _=read16 (loadBiosImage image).memory (physical ((loadBiosImage image).segments .ds) offset)
  rw [ds,fullImageEventBiosMemory_boot_word]

theorem loadEventBiosImage_runtime_rep {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    (world : BiosWorld) (rep : RuntimeEvalRep semantic (loadBiosImage image)) :
    RuntimeEvalRep semantic (loadEventBiosImage image world) := by
  have ds := rep.evaluation.heap.ds
  refine ⟨⟨?_,?_,rep.evaluation.cache⟩,?_⟩
  · refine ⟨ds,rep.evaluation.heap.capacity,rep.evaluation.heap.frontier,
      rep.evaluation.heap.domain,rep.evaluation.heap.children,?_⟩
    intro address car cdr found
    change loadWord (loadEventBiosImage image world) .ds (encodeCell address)=encodePtr car ∧
      loadWord (loadEventBiosImage image world) .ds (encodeCell address+2)=encodePtr cdr
    rw [loadEventBiosImage_boot_loadWord world ds,loadEventBiosImage_boot_loadWord world ds]
    exact rep.evaluation.heap.encoded address car cdr found
  · intro symbol car cdr found
    obtain ⟨bound,children,encoded⟩ := rep.evaluation.atomic symbol car cdr found
    refine ⟨bound,children,?_⟩
    change loadWord (loadEventBiosImage image world) .ds (encodePtr (.atom symbol))=encodePtr car ∧
      loadWord (loadEventBiosImage image world) .ds (encodePtr (.atom symbol)+2)=encodePtr cdr
    rw [loadEventBiosImage_boot_loadWord world ds,loadEventBiosImage_boot_loadWord world ds]
    exact encoded
  · apply symbol_scan_frame rep.symbols
    intro offset _bound
    change fullImageEventBiosMemory (loadBiosImage image).memory world
      (physical ((loadBiosImage image).segments .ds) (BitVec.ofNat 16 offset))=_
    rw [ds]
    exact fullImageEventBiosMemory_boot_byte _ world _

theorem fullCompile_initial_event_source_representation {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (capacity : 512+2*world.keys.length≤65534) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      EventBiosInitialImageRep image semantic (loadEventBiosImage image world) world ∧
      RuntimeRecursiveInvariant semantic ∧ FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧ semantic.eval.atomicFields=nilAtomicFields ∧
      semantic.eval.cache=0 ∧ semantic.finish≤4096 ∧
      FullImageKeyboardEnvironment (loadEventBiosImage image world) world 512 := by
  obtain ⟨semantic,initial,invariant,names,frontier,fields,cache,upper⟩ :=
    fullCompile_initial_source_representation compiled world
  exact ⟨semantic,⟨rfl,initial.heap,initial.frontier,initial.externalWorld,
    loadEventBiosImage_runtime_rep world initial.represented,initial.rootBound,
    initial.environmentBound,initial.capacity⟩,invariant,names,frontier,fields,cache,upper,
    loadEventBiosImage_keyboard_environment image world capacity⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadEventBiosImage_boot_loadWord
#print axioms SlispCompiler.Correctness.loadEventBiosImage_runtime_rep
#print axioms SlispCompiler.Correctness.fullCompile_initial_event_source_representation
