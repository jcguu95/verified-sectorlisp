import SlispCompiler.Correctness.FullImageKeyboardQueueReturnFrame
import SlispCompiler.Correctness.FullImageKeyboardQueueBiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Real dynamic IRET control/flags and charged boot frame. No hardcoded
return100 or successful history. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_control_return {before : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {image : Word}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt 0x16,2))
    (valid : FlagsImage before.flags image) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before) (rep : FullImageKeyboardQueueRep before world cursor)
    (layout : InterruptLayout before) (available : world.keys=key::remaining) (function : readByteReg before .ah=0) :
    SectorLisp.X86.BiosExecution 12 before (fullImageKeyboardQueueReturned before image) world
      {world with keys:=remaining} [.keyboard key] ∧
    (fullImageKeyboardQueueReturned before image).ip=before.ip+2 ∧
    (fullImageKeyboardQueueReturned before image).segments .cs=before.segments .cs ∧
    (fullImageKeyboardQueueReturned before image).regs .sp=before.regs .sp ∧
    (fullImageKeyboardQueueReturned before image).flags=before.flags ∧
    (fullImageKeyboardQueueReturned before image).regs .ax=key.word ∧
    (∀ point,FullImageKeyboardBootProtected before 6 point →
      (fullImageKeyboardQueueReturned before image).memory point=before.memory point) := by
  have target := fullImage_keyboard_queue_interrupt_target vector layout.ss image
  have code := fullImage_keyboard_queue_interrupt_code loaded layout.ss image
  have ss : (interruptData before 0x16 2 image).segments .ss=0x7c0 := by rw [interruptData_ss];exact layout.ss
  have initialLower := layout.lower
  have initialUpper := layout.upper
  have sp : ((interruptData before 0x16 2 image).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [interruptData_sp,word_decrement_toNat (before.regs .sp) 6 (by omega)]
  have lower : 6≤((interruptData before 0x16 2 image).regs .sp).toNat := by rw [sp];omega
  have upper : ((interruptData before 0x16 2 image).regs .sp).toNat+5<32768 := by rw [sp];omega
  have frame := fullImage_keyboard_queue_body_return_frame code target.1 ss target.2 lower upper
  have control := bios_iret_return layout (BitVec.ofNat 8 0x16) 2 image frame.1
  have flags := bios_iret_flags_preserved layout (BitVec.ofNat 8 0x16) 2 valid frame.1 frame.2
  have actual := fullImage_keyboard_queue_bios_execution decoded valid loaded vector rep layout.ss available function
  refine ⟨actual.2.2.1,control.1,control.2.1,control.2.2.1,flags,actual.2.2.2,?_⟩
  intro point safe
  have body := fullImage_keyboard_queue_body_memory_frame code target.1 ss target.2 lower
    (point:=point) (by have small := safe.2.1;omega)
    (by rw [sp];rcases safe.2.2 with below | above;exact Or.inl (by omega);exact Or.inr (by omega))
  have intFrame := interrupt_byte_frame layout (BitVec.ofNat 8 0x16) 2 image (p:=point)
    (by rcases safe.2.2 with below | above;exact Or.inl (by omega);exact Or.inr (by omega))
  exact body.trans intFrame
end SlispCompiler.Correctness
