import SlispCompiler.Correctness.FullImageKeyboardQueueMemoryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 300000
/- Independent initial vector, code and queue survive real INT stores.
Aided by Muse Spark and Codex. -/
def FullImageKeyboardQueueVectorLoaded (st : State) : Prop :=
  read16 st.memory 88=0 ∧ read16 st.memory 90=fullImageKeyboardQueueSegment

private theorem boot_store_frame (memory : Memory) (offset value : Word) (point : Address)
    (outside : point.toNat<31744 ∨ 97281≤point.toNat) :
    write16 memory (physical 0x7c0 offset) value point=memory point := by
  have address := physical_boot_toNat offset
  have upper := offset.isLt
  exact write16_interval_frame (lower:=31744) (upper:=97281)
    (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) outside

private theorem boot_store_low_word (memory : Memory) (offset value : Word) (point : Address)
    (small : point.toNat+1<31744) :
    read16 (write16 memory (physical 0x7c0 offset) value) point=read16 memory point := by
  have next := address_next_toNat (show point.toNat+1<1048576 by omega)
  unfold read16
  rw [boot_store_frame memory offset value point (Or.inl (by omega)),
    boot_store_frame memory offset value (point+1) (Or.inl (by rw [next];omega))]

theorem fullImage_keyboard_queue_interrupt_private_byte {before : State}
    (ss : before.segments .ss=0x7c0) (image : Word) (point : Address)
    (outside : 97281≤point.toNat) :
    (interruptData before 0x16 2 image).memory point=before.memory point := by
  rw [interruptData_memory,ss]
  rw [boot_store_frame _ _ _ point (Or.inr outside),boot_store_frame _ _ _ point (Or.inr outside),
    boot_store_frame _ _ _ point (Or.inr outside)]

theorem fullImage_keyboard_queue_interrupt_private_word {before : State}
    (ss : before.segments .ss=0x7c0) (image : Word) (offset : Word) :
    read16 (interruptData before 0x16 2 image).memory (physical fullImageKeyboardQueueSegment offset)=
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have address := fullImage_keyboard_private_address offset
  have upper := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1<1048576 by omega)
  unfold read16
  rw [fullImage_keyboard_queue_interrupt_private_byte ss image _ (by omega),
    fullImage_keyboard_queue_interrupt_private_byte ss image _ (by omega)]

theorem fullImage_keyboard_queue_interrupt_code {before : State}
    (loaded : FullImageKeyboardQueueCodeLoaded before) (ss : before.segments .ss=0x7c0) (image : Word) :
    FullImageKeyboardQueueCodeLoaded (interruptData before 0x16 2 image) := by
  intro index bound
  rw [fullImage_keyboard_queue_interrupt_private_byte ss image _ (by rw [fullImage_keyboard_private_address];omega)]
  exact loaded index bound

theorem fullImage_keyboard_queue_interrupt_rep {before : State} {world : BiosWorld} {cursor : Word}
    (rep : FullImageKeyboardQueueRep before world cursor) (ss : before.segments .ss=0x7c0) (image : Word) :
    FullImageKeyboardQueueRep (interruptData before 0x16 2 image) world cursor := by
  refine ⟨?_,rep.2.1,rep.2.2.1,?_⟩
  · change read16 (interruptData before 0x16 2 image).memory (physical fullImageKeyboardQueueSegment 256)=cursor
    rw [fullImage_keyboard_queue_interrupt_private_word ss image];exact rep.1
  · intro index key available
    rw [fullImage_keyboard_queue_interrupt_private_word ss image]
    exact rep.2.2.2 index key available

theorem fullImage_keyboard_queue_interrupt_target {before : State}
    (vector : FullImageKeyboardQueueVectorLoaded before) (ss : before.segments .ss=0x7c0) (image : Word) :
    (interruptData before 0x16 2 image).segments .cs=fullImageKeyboardQueueSegment ∧
    (interruptData before 0x16 2 image).ip=0 := by
  let flagsMemory := write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) image
  let csMemory := write16 flagsMemory (physical (before.segments .ss) (before.regs .sp-4)) (before.segments .cs)
  let finalMemory := write16 csMemory (physical (before.segments .ss) (before.regs .sp-6)) (before.ip+2)
  have csRead : read16 csMemory (90 : Address)=read16 before.memory 90 := by
    dsimp only [csMemory];rw [ss,boot_store_low_word _ _ _ _ (by decide)]
    dsimp only [flagsMemory];rw [ss,boot_store_low_word _ _ _ _ (by decide)]
  have ipRead : read16 finalMemory (88 : Address)=read16 before.memory 88 := by
    dsimp only [finalMemory];rw [ss,boot_store_low_word _ _ _ _ (by decide)]
    dsimp only [csMemory];rw [ss,boot_store_low_word _ _ _ _ (by decide)]
    dsimp only [flagsMemory];rw [ss,boot_store_low_word _ _ _ _ (by decide)]
  change read16 csMemory (90 : Address)=fullImageKeyboardQueueSegment ∧ read16 finalMemory (88 : Address)=0
  exact ⟨csRead.trans vector.2,ipRead.trans vector.1⟩
end SlispCompiler.Correctness
