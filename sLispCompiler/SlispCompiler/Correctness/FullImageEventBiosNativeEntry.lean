import SlispCompiler.Correctness.FullImageEventBiosNativeResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Construct the actual native CALL entry for the explicit event BIOS loader.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_event_fullImageEvalEntry_terminal {text : String} {image : Image}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld}
    (compiled : Full.compile text = .ok image)
    {limit reserve : Nat}
    (spare : ReaderSpareBytes before input.finish limit)
    (room : FullImageTerminalStackRoom input before limit (reserve+2))
    (initial : EventBiosInitialImageRep image input before world)
    (loaded : before = loadEventBiosImage image world) :
    FullImageEvalEntry image input (nativeEntryAfterCall image before)
      limit reserve := by
  have loader := loaderCorrect text image compiled
  have beforeDs : before.segments .ds = BitVec.ofNat 16 0x07c0 := by
    simp only [loaded,loadEventBiosImage,setMemory]
    rw [loader.2.2.1,
      (fullCompile_loaderCertificate compiled).addresses.dataSegment]
  have beforeSs : before.segments .ss = BitVec.ofNat 16 0x07c0 := by
    simp only [loaded,loadEventBiosImage,setMemory]
    simp [loadBiosImage, loadImage, setMemory,
      (fullCompile_loaderCertificate compiled).addresses.dataSegment]
  have certificate := fullCompile_loaderCertificate compiled
  have ssData : before.segments .ss=BitVec.ofNat 16 image.layout.segment := by
    simp [loaded,loadEventBiosImage,loadBiosImage,loadImage,setMemory]
  have codeBefore : CodeBytesLoaded image before := by
    rw [loaded]
    exact loadEventBiosImage_code world certificate.addresses.executionSegment loader.2.2.2.2.2.2.1
  have runtimeBefore : RuntimePatchesLoaded image before := by
    rw [loaded]
    exact loadEventBiosImage_runtime world certificate.addresses.executionSegment loader.2.2.2.2.2.2.2.1
  have patchedBefore : PatchedRuntimeCodeLoaded image before := by
    rw [loaded]
    exact loadEventBiosImage_patched_runtime world certificate.addresses.executionSegment
      (fullCompile_loadBiosImage_patchedRuntime compiled)
  have executable := And.intro (nativeEntryAfterCall_codeBytesLoaded certificate ssData codeBefore)
    (And.intro (nativeEntryAfterCall_runtimePatchesLoaded certificate ssData runtimeBefore)
      (nativeEntryAfterCall_patchedRuntimeCodeLoaded certificate ssData patchedBefore))
  have beforeIp : before.ip = BitVec.ofNat 16 image.entry := by
    simp only [loaded,loadEventBiosImage,setMemory]
    exact loader.1
  have beforeCs : before.segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    simp only [loaded,loadEventBiosImage,setMemory]
    exact loader.2.1
  have beforeData : before.segments .ds =
      BitVec.ofNat 16 image.layout.segment := by
    simp only [loaded,loadEventBiosImage,setMemory]
    exact loader.2.2.1
  have beforeEnvironment : before.regs .dx =
      encodePtr image.initialEnvironment := by
    simp only [loaded,loadEventBiosImage,setMemory]
    exact loader.2.2.2.2.2.1
  refine ⟨runtimeSpareRep_nativeEntryAfterCall_terminal
      ⟨initial.represented,spare⟩ room beforeDs beforeSs,
    FullImageTerminalStackRoom.native_entry_room room,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact executable.1
  · exact executable.2.1
  · exact executable.2.2
  · exact nativeEntryAfterCall_ip beforeIp
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeCs
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeData
  · have beforeSegment : before.segments .ss =
        BitVec.ofNat 16 image.layout.segment := by
      simp only [loaded,loadEventBiosImage,setMemory]
      simp [loadBiosImage, loadImage, setMemory]
    simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeSegment
  · have beforeSegment : before.segments .es =
        BitVec.ofNat 16 image.layout.segment := by
      simp only [loaded,loadEventBiosImage,setMemory]
      simp [loadBiosImage, loadImage, setMemory]
    simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeSegment
  · exact (nativeEntryAfterCall_registers (image := image)
      (machine := before)).2.1
  · simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg] using beforeEnvironment
  · exact (nativeEntryAfterCall_registers (image := image)
      (machine := before)).1
  · simp [nativeEntryAfterCall, nativeEntryCallInstruction,
      nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
      setIp, setReg, loaded,loadEventBiosImage, loadBiosImage, loadImage, initialFlags]
  · rw [(nativeEntryAfterCall_registers (image := image)
        (machine := before)).2.2, fullCompile_exit compiled]
    exact nativeEntryAfterCall_returnWord beforeIp
  · rw [initial.frontier]
    exact initial.rootBound
  · rw [initial.frontier]
    exact initial.environmentBound

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_fullImageEvalEntry_terminal
