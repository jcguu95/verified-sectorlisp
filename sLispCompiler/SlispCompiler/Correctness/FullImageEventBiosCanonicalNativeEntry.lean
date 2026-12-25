import SlispCompiler.Correctness.FullImageEventNativePrologue
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The actual loader supplies every canonical event-prologue premise and the
   same returned endpoint carries evaluator resources, data and keyboard RAM.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_event_canonical_native_entry {text : String} {image : Image} {reserve : Nat}
    (compiled : Full.compile text=.ok image) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {environment : InterruptLifecycle.Environment Memory}
    (platform : environment.platform=OperandBus.ramPlatform)
    (capacity : 512+2*world.keys.length≤65534)
    (floor : 512+(reserve+2)≤32768) (suffix : 4096+1+(reserve+2)≤32768) :
    ∃ semantic : AssemblyConcrete.RuntimeEvalState, ∃ final events,
      EventBiosInitialImageRep image semantic (loadEventBiosImage image world) world ∧
      SectorLisp.X86.RuntimeRecursiveInvariant semantic ∧ FullImageCompilerNameFrontier image semantic ∧
      FullImageSourceFrontier image semantic ∧
      FullImageEvalEntry image semantic final.bus.machine.arch 4096 reserve ∧
      RunControl.Steps environment profiles haltProfile waitProfile
        (.ordinary (fullImageCanonicalEventState (loadEventBiosImage image world))) events (.ordinary final) ∧
      events.length=3 ∧
      final.bus.machine.arch=nativeEntryAfterCall image (loadEventBiosImage image world) ∧
      SectorLisp.X86.BiosExecution 3 (loadEventBiosImage image world) final.bus.machine.arch world world [] ∧
      FullImageGcRecursiveEventQuiet (fullImageCanonicalEventState (loadEventBiosImage image world)) final ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch world 512 := by
  have loader := loaderCorrect text image compiled
  have certificate := fullCompile_loaderCertificate compiled
  have loaded := loadEventBiosImage_native_entry world certificate.addresses.executionSegment
    (fullCompile_nativeEntryLoaded compiled loader.2.2.2.2.2.2.1)
  have fixed : BitVec.ofNat 16 image.executionSegment=(0x2000 : Word) := by
    rw [certificate.addresses.executionSegment];rfl
  have trap : (loadEventBiosImage image world).flags.trap=false := by
    simp [loadEventBiosImage,loadBiosImage,loadImage,SectorLisp.X86.setMemory,initialFlags]
  obtain ⟨final,events,run,length,arch,quiet⟩ := fullImage_native_prologue_events profiles haltProfile waitProfile
    loaded loader.2.1 fixed (fullCompile_event_native_prologue_bound compiled) loader.1 platform
    (fullImageCanonicalEventState_quiet _ trap)
  obtain ⟨semantic,initial,invariant,names,frontier,spare,room⟩ :=
    fullCompile_event_initial_native_resources compiled world floor suffix
  have entry := fullCompile_event_fullImageEvalEntry_terminal compiled spare room initial rfl
  have data := fullCompile_event_native_call_data compiled world names spare.ordered
  have keyboard := fullCompile_event_native_call_keyboard compiled world capacity
  have bios := fullCompile_event_native_entry_bios_execution compiled world
  refine ⟨semantic,final,events,initial,invariant,names,frontier,?_,run,length,arch,?_,quiet,?_,?_⟩
  · rw [arch];exact entry
  · rw [arch];exact bios
  · rw [arch];exact data
  · rw [arch];exact keyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_canonical_native_entry
