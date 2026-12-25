import SlispCompiler.Correctness.FullImageEventBiosNativeEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Execute the decoder-certified BX/AX/CALL prologue from actual event BIOS
   initialization, without changing the source world. Aided by Muse Spark and Codex. -/
theorem fullCompile_event_native_entry_bios_execution {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld) :
    SectorLisp.X86.BiosExecution 3 (loadEventBiosImage image world)
      (nativeEntryAfterCall image (loadEventBiosImage image world)) world world [] := by
  have loader := loaderCorrect text image compiled
  have certificate := fullCompile_loaderCertificate compiled
  have loaded := loadEventBiosImage_native_entry world certificate.addresses.executionSegment
    (fullCompile_nativeEntryLoaded compiled loader.2.2.2.2.2.2.1)
  exact bios_execution_base_steps (nativeEntry_runtime_three_steps loaded loader.2.1 loader.1) world

theorem fullCompile_event_initial_native_entry_exists {text : String} {image : Image} {reserve : Nat}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (floor : 512+(reserve+2)≤32768) (suffix : 4096+1+(reserve+2)≤32768) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState,
      EventBiosInitialImageRep image semantic (loadEventBiosImage image world) world ∧
      RuntimeRecursiveInvariant semantic ∧ FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧
      FullImageEvalEntry image semantic (nativeEntryAfterCall image (loadEventBiosImage image world)) 4096 reserve ∧
      SectorLisp.X86.BiosExecution 3 (loadEventBiosImage image world)
        (nativeEntryAfterCall image (loadEventBiosImage image world)) world world [] := by
  obtain ⟨semantic,initial,invariant,names,frontier,spare,room⟩ :=
    fullCompile_event_initial_native_resources compiled world floor suffix
  exact ⟨semantic,initial,invariant,names,frontier,
    fullCompile_event_fullImageEvalEntry_terminal compiled spare room initial rfl,
    fullCompile_event_native_entry_bios_execution compiled world⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_native_entry_bios_execution
#print axioms SlispCompiler.Correctness.fullCompile_event_initial_native_entry_exists
