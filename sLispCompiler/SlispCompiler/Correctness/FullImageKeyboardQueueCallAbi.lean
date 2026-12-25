import SlispCompiler.Correctness.FullImageKeyboardQueueRegisterAbi
import SlispCompiler.Correctness.FullImageKeyboardQueueRemainingKeys
import SlispCompiler.Correctness.FullImageKeyboardQueueControlReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Real single-call ABI and reusable input environment. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_call_byte_frame {before : State} {image : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (layout : InterruptLayout before) {point : Address} (below : point.toNat<196864)
    (outside : point.toNat<31744+(before.regs .sp).toNat-12 ∨ 31744+(before.regs .sp).toNat≤point.toNat) :
    (fullImageKeyboardQueueReturned before image).memory point=before.memory point := by
  have target := fullImage_keyboard_queue_interrupt_target vector layout.ss image
  have code := fullImage_keyboard_queue_interrupt_code loaded layout.ss image
  have initialLower := layout.lower
  have sp : ((interruptData before 0x16 2 image).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [interruptData_sp,word_decrement_toNat (before.regs .sp) 6 (by omega)]
  have body := fullImage_keyboard_queue_body_memory_frame code target.1
    (by rw [interruptData_ss];exact layout.ss) target.2 (by rw [sp];omega) below
    (by rw [sp];rcases outside with left | right;exact Or.inl (by omega);exact Or.inr (by omega))
  have original := interrupt_byte_frame layout (BitVec.ofNat 8 0x16) 2 image (p:=point)
    (by rcases outside with left | right;exact Or.inl (by omega);exact Or.inr (by omega))
  exact body.trans original

/-- All original non-AX registers and segments return, while the next RAM
queue and code/vector remain ready for another actual keyboard call. -/
theorem fullImage_keyboard_queue_call_abi {before : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {image : Word}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt 0x16,2))
    (valid : FlagsImage before.flags image) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before) (rep : FullImageKeyboardQueueRep before world cursor)
    (layout : InterruptLayout before) (available : world.keys=key::remaining)
    (function : readByteReg before .ah=0) (bx : before.regs .bx=2) :
    (∀ reg,reg≠.ax → (fullImageKeyboardQueueReturned before image).regs reg=before.regs reg) ∧
    (fullImageKeyboardQueueReturned before image).segments=before.segments ∧
    FullImageKeyboardQueueRep (fullImageKeyboardQueueReturned before image) {world with keys:=remaining} (cursor+2) ∧
    FullImageKeyboardQueueCodeLoaded (fullImageKeyboardQueueReturned before image) ∧
    FullImageKeyboardQueueVectorLoaded (fullImageKeyboardQueueReturned before image) := by
  have target := fullImage_keyboard_queue_interrupt_target vector layout.ss image
  have code := fullImage_keyboard_queue_interrupt_code loaded layout.ss image
  have ss : (interruptData before 0x16 2 image).segments .ss=0x7c0 := by rw [interruptData_ss];exact layout.ss
  have initialLower := layout.lower
  have sp : ((interruptData before 0x16 2 image).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [interruptData_sp,word_decrement_toNat (before.regs .sp) 6 (by omega)]
  have body := fullImage_keyboard_queue_body_register_abi code target.1 ss target.2 (by rw [sp];omega)
  have control := fullImage_keyboard_queue_control_return decoded valid loaded vector rep layout available function
  have enteredRep := fullImage_keyboard_queue_interrupt_rep rep layout.ss image
  have enteredBx : (interruptData before 0x16 2 image).regs .bx=2 := bx
  have remainingRep := fullImage_keyboard_queue_body_remaining_keys code target.1 ss target.2 enteredBx enteredRep available
  have bodyCode := fullImage_keyboard_queue_body_cpu_steps code target.1 ss target.2
  refine ⟨?_,?_,remainingRep,bodyCode.2.2.1,?_⟩
  · intro reg notAx
    by_cases isSp : reg=.sp
    · subst reg;exact control.2.2.2.1
    change (if reg=.sp then _ else (fullImageKeyboardQueueExited before image).regs reg)=before.regs reg
    rw [if_neg isSp]
    exact (body.1 reg notAx).trans (interruptData_register_frame before 0x16 2 image reg isSp)
  · funext segment
    by_cases isCs : segment=.cs
    · subst segment;exact control.2.2.1
    change (if segment=.cs then _ else (fullImageKeyboardQueueExited before image).segments segment)=before.segments segment
    rw [if_neg isCs]
    have same : (fullImageKeyboardQueueExited before image).segments=(interruptData before 0x16 2 image).segments := body.2
    rw [same]
    change (if segment=.cs then _ else before.segments segment)=_
    exact if_neg isCs
  · have bytes : ∀ point : Address,point.toNat<92 →
        (fullImageKeyboardQueueReturned before image).memory point=before.memory point := by
      intro point small
      exact fullImage_keyboard_queue_call_byte_frame loaded vector layout (by omega) (Or.inl (by omega))
    constructor
    · change read16 (fullImageKeyboardQueueReturned before image).memory (88 : Address)=0
      unfold read16;rw [bytes 88 (by decide),bytes (88+1) (by decide)];exact vector.1
    · change read16 (fullImageKeyboardQueueReturned before image).memory (90 : Address)=fullImageKeyboardQueueSegment
      unfold read16;rw [bytes 90 (by decide),bytes (90+1) (by decide)];exact vector.2
end SlispCompiler.Correctness
