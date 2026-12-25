import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
import SlispCompiler.Correctness.FullImageEchoQueueReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Preserve the repeatable keyboard environment through actual firmware RAM
   frames, not arbitrary successful executions. Aided by Muse Spark and Codex. -/

theorem fullImage_firmware_keyboard_word {before out : State}
    (frame : FullImageFirmwareMemoryFrame before out) (offset : Word) :
    read16 out.memory (physical fullImageKeyboardQueueSegment offset)=
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat
    (show (physical fullImageKeyboardQueueSegment offset).toNat+1<1048576 by rw [point];omega)
  unfold read16
  rw [frame _ (Or.inr (by rw [point];omega)),frame _ (Or.inr (by rw [next,point];omega))]

theorem fullImage_firmware_keyboard_queue {before out : State} {world after : BiosWorld} {cursor : Word}
    (frame : FullImageFirmwareMemoryFrame before out)
    (queue : FullImageKeyboardQueueRep before world cursor) (keys : after.keys=world.keys) :
    FullImageKeyboardQueueRep out after cursor := by
  refine ⟨?_,queue.2.1,?_,?_⟩
  · change read16 out.memory (physical fullImageKeyboardQueueSegment 256)=cursor
    exact (fullImage_firmware_keyboard_word frame 256).trans queue.1
  · rw [keys];exact queue.2.2.1
  · intro index key found
    rw [fullImage_firmware_keyboard_word frame]
    exact queue.2.2.2 index key (by simpa only [keys] using found)

theorem fullImage_firmware_keyboard_code {before out : State}
    (frame : FullImageFirmwareMemoryFrame before out)
    (code : FullImageKeyboardQueueCodeLoaded before) : FullImageKeyboardQueueCodeLoaded out := by
  intro index bound
  rw [frame _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
  exact code index bound

theorem fullImage_firmware_keyboard_vector {before out : State}
    (frame : FullImageFirmwareMemoryFrame before out)
    (vector : FullImageKeyboardQueueVectorLoaded before) : FullImageKeyboardQueueVectorLoaded out := by
  have low (point : Address) (bound : point.toNat<31744) : out.memory point=before.memory point := frame _ (Or.inl bound)
  constructor
  · change read16 out.memory 88=0
    unfold read16
    rw [low 88 (by decide),low (88+1) (by decide)]
    exact vector.1
  · change read16 out.memory 90=fullImageKeyboardQueueSegment
    unfold read16
    rw [low 90 (by decide),low (90+1) (by decide)]
    exact vector.2

/-- Only equality of the unconsumed external key list is needed; the real
cursor, handler bytes, BIOS vectors and teletype stub are all transported. -/
theorem FullImageFirmwareMemoryFrame.keyboard_environment {before out : State} {world after : BiosWorld} {cursor : Word}
    (frame : FullImageFirmwareMemoryFrame before out)
    (keyboard : FullImageKeyboardEnvironment before world cursor) (keys : after.keys=world.keys) :
    FullImageKeyboardEnvironment out after cursor :=
  ⟨fullImage_firmware_keyboard_queue frame keyboard.queue keys,
    fullImage_firmware_keyboard_code frame keyboard.code,
    fullImage_firmware_keyboard_vector frame keyboard.vector,frame.teletype keyboard.stub⟩

/-- The actual bounded Cons writes provide this frame. No caller-supplied
private-queue byte equality or machine child execution is assumed. -/
theorem fullImage_cons_keyboard_environment {machine : State} {world : BiosWorld} {cursor : Word} {heap : Heap} {next : Nat}
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (represented : MachineHeap machine heap next)
    (bx : machine.regs .bx=2) (capacity : next+1<8192) :
    FullImageKeyboardEnvironment (cons6 machine) world cursor :=
  (fullImage_firmware_cons_memory_frame represented bx capacity).keyboard_environment keyboard rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_firmware_keyboard_word
#print axioms SlispCompiler.Correctness.fullImage_firmware_keyboard_queue
#print axioms SlispCompiler.Correctness.fullImage_firmware_keyboard_code
#print axioms SlispCompiler.Correctness.fullImage_firmware_keyboard_vector
#print axioms SlispCompiler.Correctness.FullImageFirmwareMemoryFrame.keyboard_environment
#print axioms SlispCompiler.Correctness.fullImage_cons_keyboard_environment
