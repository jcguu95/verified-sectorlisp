import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Protected interpreter bytes exclude the real six-byte INT save slot.
Firmware may update its own BDA, queue and display memory outside this boot
segment window; global RAM preservation is not silently required. -/
def KeyboardBootProtected (before : State) (point : Address) : Prop :=
  31744 ≤ point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+((before.regs .sp).toNat-6) ∨ 31744+(before.regs .sp).toNat≤point.toNat)

/-- Independent keyboard firmware ABI obligations on a real INT-entered
state and actual firmware exit. Saved return bytes and stack are protected;
status flags may change, but the actual saved control bits must restore DF/IF/TF.
No Lisp/token/key word or desired CPU return state appears in this frame. -/
structure KeyboardFirmwareFrame (before exited : State) (image : Word) : Prop where
  returned : BiosReturnFrame (interruptData before (BitVec.ofNat 8 22) 2 image) exited
  registers : ∀ reg, reg ≠ .ax → reg ≠ .sp →
    exited.regs reg=(interruptData before (BitVec.ofNat 8 22) 2 image).regs reg
  segments : ∀ segment, segment ≠ .cs → exited.segments segment=before.segments segment
  direction : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).direction=before.flags.direction
  interrupt : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).interrupt=before.flags.interrupt
  trap : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).trap=before.flags.trap
  bytes : ∀ point : Address, KeyboardBootProtected before point →
    exited.memory point=(interruptData before (BitVec.ofNat 8 22) 2 image).memory point

structure GetTokenKeyboardPost (before out : State) (key : BiosKey) (world after : BiosWorld) : Prop where
  entry : out.ip=100
  result : out.regs .ax=key.word
  queue : world.keys=key::after.keys
  teletype : after.teletype=world.teletype
  stack : out.regs .sp=before.regs .sp
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, KeyboardBootProtected before point → out.memory point=before.memory point

/-- A genuine decoded INT98, actual firmware Steps and decoded IRET plus
BiosService observation derive the processed key, queue update, original
return100 and CPU/boot-memory frame. Firmware termination and its independent
ABI are required witnesses, not a successful token/Lisp output assumption.
This theorem covers any supplied serviced run satisfying that ABI; it does
not claim arbitrary firmware/hardware or all unannotated CPU runs conform. -/
theorem get_token_keyboard_call_execution {before exited : State} {image : Word} {firmwareCount : Nat}
    {key : BiosKey} {world after : BiosWorld}
    (layout : InterruptLayout before) (entry : before.ip=98) (valid : FlagsImage before.flags image)
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 22),2))
    (firmware : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
    (service : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world after (.keyboard key))
    (abi : KeyboardFirmwareFrame before exited image) :
    BiosMachineCall (firmwareCount+2) before (iretData exited) world after (.keyboard key) ∧
      ArchitectureCore.Steps (firmwareCount+2) before (iretData exited) ∧
      BiosExecution (firmwareCount+2) before (iretData exited) world after [.keyboard key] ∧
      GetTokenKeyboardPost before (iretData exited) key world after := by
  have call : BiosMachineCall (firmwareCount+2) before (iretData exited) world after (.keyboard key) :=
    .run decoded valid firmware returned service rfl
  have bios : BiosExecution (firmwareCount+2) before (iretData exited) world after [.keyboard key] := by
    simpa only [Nat.add_zero] using BiosExecution.service call (BiosExecution.zero (iretData exited) after)
  have cpuReturn := bios_iret_return layout (BitVec.ofNat 8 22) 2 image abi.returned
  have keyResult := bios_keyboard_iret_result service
  have worldPost : world.keys=key::after.keys ∧ after.teletype=world.teletype := by
    cases service
    exact ⟨by assumption,rfl⟩
  have registers : ∀ reg, reg ≠ .ax → (iretData exited).regs reg=before.regs reg := by
    intro reg notAx
    by_cases stack : reg=.sp
    · subst reg
      exact cpuReturn.2.2.1
    · exact (cpuReturn.2.2.2.2.1 reg stack).trans
        ((abi.registers reg notAx stack).trans (interruptData_register_frame before _ 2 image reg stack))
  have segments : (iretData exited).segments=before.segments := by
    funext segment
    by_cases cs : segment=.cs
    · subst segment
      exact cpuReturn.2.1
    · exact (cpuReturn.2.2.2.2.2.1 segment cs).trans (abi.segments segment cs)
  have bytes : ∀ point : Address, KeyboardBootProtected before point → (iretData exited).memory point=before.memory point := by
    intro point protection
    exact (abi.bytes point protection).trans (interrupt_byte_frame layout (BitVec.ofNat 8 22) 2 image protection.2.2)
  have flags := cpuReturn.2.2.2.1
  have post : GetTokenKeyboardPost before (iretData exited) key world after :=
    ⟨by rw [cpuReturn.1,entry]; rfl,keyResult,worldPost.1,worldPost.2,cpuReturn.2.2.1,registers,segments,
      by rw [flags]; exact abi.direction,by rw [flags]; exact abi.interrupt,by rw [flags]; exact abi.trap,bytes⟩
  exact ⟨call,bios_execution_steps bios,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_keyboard_call_execution
