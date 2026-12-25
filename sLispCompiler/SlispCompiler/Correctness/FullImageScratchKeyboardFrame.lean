import SlispCompiler.Correctness.FullImageEchoMachineFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
/- Queue RAM and IVT survive the actual charged boot-stack scratch.
Aided by Muse Spark and Codex. -/

/-- Every high physical byte is disjoint from boot-stack scratch, even
without a source heap or a successful BIOS execution premise. -/
theorem fullImage_scratch_high_byte {before out : State} {used : Nat}
    (frame : FullImageScratchFrame before out used) (point : Address)
    (high : 97281 ≤ point.toNat) : out.memory point = before.memory point := by
  exact frame.bytes point (Or.inr (by have bound := (before.regs .sp).isLt; omega))

/-- Both bytes of every private queue word are above the boot stack. -/
theorem fullImage_scratch_keyboard_word {before out : State} {used : Nat}
    (frame : FullImageScratchFrame before out used) (offset : Word) :
    read16 out.memory (physical fullImageKeyboardQueueSegment offset) =
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat
    (show (physical fullImageKeyboardQueueSegment offset).toNat+1 < 1048576 by rw [point]; omega)
  unfold read16
  rw [fullImage_scratch_high_byte frame _ (by rw [point]; omega),
    fullImage_scratch_high_byte frame _ (by rw [next, point]; omega)]

/-- Unconsumed keys and the actual cursor remain usable in the same RAM.
Only world.keys matters to this representation. -/
theorem fullImage_scratch_keyboard_queue {before out : State} {used : Nat}
    {world after : BiosWorld} {cursor : Word}
    (frame : FullImageScratchFrame before out used)
    (queue : FullImageKeyboardQueueRep before world cursor) (keys : after.keys = world.keys) :
    FullImageKeyboardQueueRep out after cursor := by
  refine ⟨?_, queue.2.1, ?_, ?_⟩
  · change read16 out.memory (physical fullImageKeyboardQueueSegment 256) = cursor
    exact (fullImage_scratch_keyboard_word frame 256).trans queue.1
  · rw [keys]
    exact queue.2.2.1
  · intro index key found
    rw [fullImage_scratch_keyboard_word frame]
    apply queue.2.2.2 index key
    simpa only [keys] using found

/-- The complete private keyboard handler remains loaded. -/
theorem fullImage_scratch_keyboard_code {before out : State} {used : Nat}
    (frame : FullImageScratchFrame before out used)
    (code : FullImageKeyboardQueueCodeLoaded before) : FullImageKeyboardQueueCodeLoaded out := by
  intro index bound
  rw [fullImage_scratch_high_byte frame _ (by rw [fullImage_keyboard_private_address]; omega)]
  exact code index bound

/-- The four low IVT bytes are below every well-founded boot-stack scratch. -/
theorem fullImage_scratch_keyboard_vector {before out : State} {used : Nat}
    (frame : FullImageScratchFrame before out used) (lower : used ≤ (before.regs .sp).toNat)
    (vector : FullImageKeyboardQueueVectorLoaded before) : FullImageKeyboardQueueVectorLoaded out := by
  have low : ∀ point : Address, point.toNat < 31744 → out.memory point = before.memory point := by
    intro point bound
    exact frame.bytes point (Or.inl (by omega))
  constructor
  · change read16 out.memory 88 = 0
    unfold read16
    rw [low 88 (by decide), low (88+1) (by decide)]
    exact vector.1
  · change read16 out.memory 90 = fullImageKeyboardQueueSegment
    unfold read16
    rw [low 90 (by decide), low (90+1) (by decide)]
    exact vector.2

/-- Construct the BIOS witness from initial stub bytes and retain the RAM
queue, code and vector at that SAME real returned endpoint. -/
theorem fullImage_teletype_stub_keyboard_environment {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit reserve : Nat} {cursor : Word}
    (world : BiosWorld) (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 6 ≤ reserve)
    (loaded : FullImageTeletypeStubLoaded before) (function : readByteReg before .ah = 14)
    (queue : FullImageKeyboardQueueRep before world cursor)
    (code : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before) :
    ∃ witness : TeletypeFirmwareWitness before world,
      witness.firmwareCount = 0 ∧
      FullImageExecutionPre image semantic (iretData witness.exited) limit reserve ∧
      FullImageKeyboardQueueRep (iretData witness.exited) witness.after cursor ∧
      FullImageKeyboardQueueCodeLoaded (iretData witness.exited) ∧
      FullImageKeyboardQueueVectorLoaded (iretData witness.exited) ∧
      FullImageTeletypeStubLoaded (iretData witness.exited) ∧
      (∀ reg, (iretData witness.exited).regs reg = before.regs reg) ∧
      witness.request = teletypeRequest before ∧
      witness.after = {world with teletype := world.teletype++[witness.request]} := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  obtain ⟨witness, count, _, returned, stub, request, after⟩ :=
    fullImage_teletype_stub_common world compiled pre covered loaded function
  have machine := fullImage_echo_zero_machine_frame layout witness count
  have keys : witness.after.keys = world.keys := by rw [after]
  exact ⟨witness, count, returned,
    fullImage_scratch_keyboard_queue machine.1 queue keys,
    fullImage_scratch_keyboard_code machine.1 code,
    fullImage_scratch_keyboard_vector machine.1 (by have lower := layout.lower; omega) vector,
    stub, machine.2.1, request, after⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_scratch_high_byte
#print axioms SlispCompiler.Correctness.fullImage_scratch_keyboard_word
#print axioms SlispCompiler.Correctness.fullImage_scratch_keyboard_queue
#print axioms SlispCompiler.Correctness.fullImage_scratch_keyboard_code
#print axioms SlispCompiler.Correctness.fullImage_scratch_keyboard_vector
#print axioms SlispCompiler.Correctness.fullImage_teletype_stub_keyboard_environment
