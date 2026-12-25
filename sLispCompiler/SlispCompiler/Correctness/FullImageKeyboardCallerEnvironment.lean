import SlispCompiler.Correctness.FullImageEchoQueueReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual keyboard cache/CALL retains the repeatable BIOS environment.
Aided by Muse Spark and Codex. -/

/-- A charged scratch interval preserves both independent BIOS interfaces. -/
theorem FullImageKeyboardEnvironment.scratch_frame {before out : State}
    {world after : BiosWorld} {cursor : Word} {used : Nat}
    (environment : FullImageKeyboardEnvironment before world cursor)
    (frame : FullImageScratchFrame before out used) (lower : used ≤ (before.regs .sp).toNat)
    (keys : after.keys = world.keys) : FullImageKeyboardEnvironment out after cursor := by
  have low : ∀ point : Address, point.toNat < 31744 → out.memory point = before.memory point := by
    intro point bound
    exact frame.bytes point (Or.inl (by omega))
  refine ⟨fullImage_scratch_keyboard_queue frame environment.queue keys,
    fullImage_scratch_keyboard_code frame environment.code,
    fullImage_scratch_keyboard_vector frame lower environment.vector, ?_⟩
  constructor
  · rw [low 64 (by decide)]; exact environment.stub.vector0
  · rw [low 65 (by decide)]; exact environment.stub.vector1
  · rw [low 66 (by decide)]; exact environment.stub.vector2
  · rw [low 67 (by decide)]; exact environment.stub.vector3
  · rw [fullImage_scratch_high_byte frame _ (by decide)]; exact environment.stub.stub

/-- The actual near CALL stores its return word in boot RAM while leaving
private queue RAM and both BIOS vectors/stub intact. -/
theorem FullImageKeyboardEnvironment.raw_call {before : State} {world : BiosWorld} {cursor : Word}
    {target rawTarget : Nat} (environment : FullImageKeyboardEnvironment before world cursor)
    (ss : before.segments .ss = 0x7c0) (lower : 2 ≤ (before.regs .sp).toNat) :
    FullImageKeyboardEnvironment (fullImageGetTokenRawCalled before target rawTarget) world cursor := by
  let stored := storeWord before .ss (before.regs .sp-2) (before.ip+3)
  have offset : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (before.segments .ss) (before.regs .sp-2)).toNat =
      31744+(before.regs .sp).toNat-2 := by
    rw [ss, physical_boot_toNat, offset]
    omega
  have frame : FullImageScratchFrame before stored 2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro point outside
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) (before.ip+3) point = _
    exact write16_interval_frame (lower := 31744+(before.regs .sp).toNat-2)
      (upper := 31744+(before.regs .sp).toNat)
      (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) outside
  exact (environment.scratch_frame frame lower rfl).memory_frame (by rfl)

private theorem native_cache_call_registers (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).regs .dx = machine.regs .dx ∧
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).regs .bp = machine.regs .ax := by
  exact ⟨rfl, rfl⟩

private theorem keyboard_clear_dx (machine : State) :
    (fullImageGetTokenKeyboardCleared machine).regs .dx = machine.regs .dx := rfl

/-- Initial keyboard RAM derives the reusable environment and exact DX/BP
roles at the genuine fifteen-step native cache/CALL state. -/
theorem fullCompile_getToken_keyboard_queue_caller_environment {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
    let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
    FullImageKeyboardEnvironment called {world with keys := remaining} (cursor+2) ∧
    called.regs .dx = before.regs .dx ∧ called.regs .bp = key.word := by
  let cleared := fullImageGetTokenKeyboardCleared before
  let returned := fullImageKeyboardQueueReturned cleared flagsImage
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have ss : cleared.segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout cleared := ⟨ss, by have lower : 512+reserve ≤ (cleared.regs .sp).toNat := clearPre.room.lower; omega, clearPre.room.upper⟩
  have abi := fullImage_keyboard_queue_call_abi decoded valid loaded vector keys layout available
    (fullImage_getToken_keyboard_clear_function before) clearPre.bx
  have environment : FullImageKeyboardEnvironment returned {world with keys := remaining} (cursor+2) :=
    ⟨keyboard.2.2.2.1, abi.2.2.2.1, abi.2.2.2.2, keyboard.2.2.2.2.1⟩
  have cached := fullImage_getToken_keyboard_cached_common keyboard.2.2.1
  have cachedEnvironment := environment.memory_frame (out := fullImageGetTokenKeyboardCached returned) (by rfl)
  have cachedSs : (fullImageGetTokenKeyboardCached returned).segments .ss = 0x7c0 := by
    rw [cached.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  refine ⟨cachedEnvironment.raw_call cachedSs (by have lower : 512+reserve ≤ ((fullImageGetTokenKeyboardCached returned).regs .sp).toNat := cached.room.lower; omega), ?_, ?_⟩
  · exact (native_cache_call_registers returned target).1.trans
      ((abi.1 .dx (by decide)).trans (keyboard_clear_dx before))
  · exact (native_cache_call_registers returned target).2.trans keyboard.2.2.2.2.2.1
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.scratch_frame
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.raw_call
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_caller_environment
