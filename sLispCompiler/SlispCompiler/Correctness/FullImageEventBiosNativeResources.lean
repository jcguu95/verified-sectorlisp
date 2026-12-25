import SlispCompiler.Correctness.FullImageEventBiosInitialRepresentation
import SlispCompiler.Correctness.FullImageInitialSpareNativeEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Initial resources are transported from exact compiler allocation and loader
   writes, without assuming a completed execution. Aided by Muse Spark and Codex. -/
theorem loadEventBiosImage_reader_spare {image : Image} {finish limit : Nat}
    (world : BiosWorld) (ds : (loadBiosImage image).segments .ds=0x7c0)
    (spare : ReaderSpareBytes (loadBiosImage image) finish limit) :
    ReaderSpareBytes (loadEventBiosImage image world) finish limit := by
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  have old := spare.bytes offset above below
  change fullImageEventBiosMemory (loadBiosImage image).memory world
    (physical ((loadBiosImage image).segments .ds) (BitVec.ofNat 16 offset))=0
  rw [ds,fullImageEventBiosMemory_boot_byte]
  rw [ds] at old
  exact old

theorem loadEventBiosImage_terminal_room {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve : Nat} (world : BiosWorld)
    (room : FullImageTerminalStackRoom semantic (loadBiosImage image) limit reserve) :
    FullImageTerminalStackRoom semantic (loadEventBiosImage image world) limit reserve :=
  ⟨room.lower,room.upper,room.spare,room.atomic⟩

theorem loadEventBiosImage_patched_runtime {image : Image} (world : BiosWorld)
    (segment : image.executionSegment=0x2000)
    (loaded : PatchedRuntimeCodeLoaded image (loadBiosImage image)) :
    PatchedRuntimeCodeLoaded image (loadEventBiosImage image world) := by
  obtain ⟨byte,members,bytes⟩ := loaded
  refine ⟨byte,members,?_⟩
  intro offset bound
  have old := bytes offset bound
  change fullImageEventBiosMemory (loadBiosImage image).memory world _=byte offset
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl,fullImageEventBiosMemory_native_byte]
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl] at old
  exact old

theorem fullCompile_event_initial_native_resources {text : String} {image : Image} {reserve : Nat}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (floor : 512+(reserve+2)≤32768) (suffix : 4096+1+(reserve+2)≤32768) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      EventBiosInitialImageRep image semantic (loadEventBiosImage image world) world ∧
      RuntimeRecursiveInvariant semantic ∧ FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧
      ReaderSpareBytes (loadEventBiosImage image world) semantic.finish 4096 ∧
      FullImageTerminalStackRoom semantic (loadEventBiosImage image world) 4096 (reserve+2) := by
  obtain ⟨semantic,initial,invariant,names,frontier,fields,_cache,upper⟩ :=
    fullCompile_initial_source_representation compiled world
  have ds : (loadBiosImage image).segments .ds=0x7c0 := initial.represented.evaluation.heap.ds
  exact ⟨semantic,⟨rfl,initial.heap,initial.frontier,initial.externalWorld,
    loadEventBiosImage_runtime_rep world initial.represented,initial.rootBound,
    initial.environmentBound,initial.capacity⟩,invariant,names,frontier,
    loadEventBiosImage_reader_spare world ds (fullCompile_initial_reader_spare compiled initial upper),
    loadEventBiosImage_terminal_room world (fullCompile_initial_terminal_stack_room compiled fields floor suffix)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadEventBiosImage_reader_spare
#print axioms SlispCompiler.Correctness.loadEventBiosImage_terminal_room
#print axioms SlispCompiler.Correctness.loadEventBiosImage_patched_runtime
#print axioms SlispCompiler.Correctness.fullCompile_event_initial_native_resources
