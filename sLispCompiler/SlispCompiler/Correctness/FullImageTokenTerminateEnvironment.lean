import SlispCompiler.Correctness.FullImageTokenTerminateResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- True private keyboard environment through token scratch terminator.
Aided by Muse Spark and Codex. -/
private theorem queue_word {before : State} (ds : before.segments .ds = 0x7c0)
    (scratch : 32768 ≤ (before.regs .di).toNat) (offset : Word) :
    read16 (getTokenTerminate before).memory (physical fullImageKeyboardQueueSegment offset) =
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1 < 1048576 by rw [point];omega)
  unfold read16
  rw [fullImage_token_terminate_byte_frame ds scratch _ (Or.inr (by rw [point];omega)),
    fullImage_token_terminate_byte_frame ds scratch _ (Or.inr (by rw [next,point];omega))]

/-- The actual high store preserves the cursor, remaining input words, handler
code and both BIOS interfaces in the same RAM, without rebuilding them. -/
theorem FullImageKeyboardEnvironment.token_terminate {before : State} {world : BiosWorld} {cursor : Word}
    (environment : FullImageKeyboardEnvironment before world cursor)
    (ds : before.segments .ds = 0x7c0) (scratch : 32768 ≤ (before.regs .di).toNat) :
    FullImageKeyboardEnvironment (getTokenTerminate before) world cursor := by
  have low : ∀ point : Address, point.toNat < 64512 → (getTokenTerminate before).memory point = before.memory point :=
    fun point bound => fullImage_token_terminate_byte_frame ds scratch point (Or.inl bound)
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,environment.queue.2.1,environment.queue.2.2.1,?_⟩
    · change read16 (getTokenTerminate before).memory (physical fullImageKeyboardQueueSegment 256) = cursor
      exact (queue_word ds scratch 256).trans environment.queue.1
    · intro index key found
      rw [queue_word ds scratch]
      exact environment.queue.2.2.2 index key found
  · intro index bound
    rw [fullImage_token_terminate_byte_frame ds scratch _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
    exact environment.code index bound
  · constructor
    · change read16 (getTokenTerminate before).memory 88 = 0
      unfold read16
      rw [low 88 (by decide),low (88+1) (by decide)]
      exact environment.vector.1
    · change read16 (getTokenTerminate before).memory 90 = fullImageKeyboardQueueSegment
      unfold read16
      rw [low 90 (by decide),low (90+1) (by decide)]
      exact environment.vector.2
  · constructor
    · rw [low 64 (by decide)];exact environment.stub.vector0
    · rw [low 65 (by decide)];exact environment.stub.vector1
    · rw [low 66 (by decide)];exact environment.stub.vector2
    · rw [low 67 (by decide)];exact environment.stub.vector3
    · rw [fullImage_token_terminate_byte_frame ds scratch _ (Or.inr (by decide))];exact environment.stub.stub

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.token_terminate
