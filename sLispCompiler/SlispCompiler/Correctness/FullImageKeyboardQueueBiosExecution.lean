import SlispCompiler.Correctness.FullImageKeyboardQueueInterruptEntry
import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 300000
/- Actual INT, ten firmware instructions and IRET from independent RAM.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardQueueExited (before : State) (image : Word) : State :=
  fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs (interruptData before 0x16 2 image))
def fullImageKeyboardQueueReturned (before : State) (image : Word) : State :=
  iretData (fullImageKeyboardQueueExited before image)

/-- The twelve actual instructions produce one ordered keyboard event and
consume its independently represented next key. Return ABI and repeated queue
representation are separate duties, not silently granted by BiosService. -/
theorem fullImage_keyboard_queue_bios_execution {before : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {image : Word}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt 0x16,2))
    (valid : FlagsImage before.flags image) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before) (rep : FullImageKeyboardQueueRep before world cursor)
    (ss : before.segments .ss=0x7c0) (available : world.keys=key::remaining)
    (function : readByteReg before .ah=0) :
    BiosMachineCall 12 before (fullImageKeyboardQueueReturned before image) world
      {world with keys:=remaining} (.keyboard key) ∧
    ArchitectureCore.Steps 12 before (fullImageKeyboardQueueReturned before image) ∧
    SectorLisp.X86.BiosExecution 12 before (fullImageKeyboardQueueReturned before image) world
      {world with keys:=remaining} [.keyboard key] ∧
    (fullImageKeyboardQueueReturned before image).regs .ax=key.word := by
  have target := fullImage_keyboard_queue_interrupt_target vector ss image
  have enteredCode := fullImage_keyboard_queue_interrupt_code loaded ss image
  have enteredRep := fullImage_keyboard_queue_interrupt_rep rep ss image
  have enteredSs : (interruptData before 0x16 2 image).segments .ss=0x7c0 := by rw [interruptData_ss,ss]
  have body := fullImage_keyboard_queue_body_cpu_steps enteredCode target.1 enteredSs target.2
  have headWord := enteredRep.2.2.2 0 key (by rw [available];rfl)
  have enteredCursor : read16 (interruptData before 0x16 2 image).memory
      (physical fullImageKeyboardQueueSegment 256)=cursor := enteredRep.1
  have actualKey : (fullImageKeyboardQueueExited before image).regs .ax=key.word :=
    fullImage_keyboard_queue_body_key enteredCode target.1 enteredSs target.2 enteredCursor (by simpa using headWord)
  have enteredFunction : readByteReg (interruptData before 0x16 2 image) .ah=0 := function
  have service : BiosService (interruptData before 0x16 2 image) (fullImageKeyboardQueueExited before image)
      world {world with keys:=remaining} (.keyboard key) := .keyboard world key remaining available enteredFunction actualKey
  have call : BiosMachineCall 12 before (fullImageKeyboardQueueReturned before image)
      world {world with keys:=remaining} (.keyboard key) := .run decoded valid body.1 body.2.2.2 service rfl
  exact ⟨call,bios_machine_call_steps call,.service call (.zero _ _),bios_keyboard_iret_result service⟩
end SlispCompiler.Correctness
