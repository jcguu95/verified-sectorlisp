import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Protected interpreter bytes exclude the real six-byte INT save slot.
Firmware may update its own BDA, queue and display memory outside this boot
segment window; global RAM preservation is not silently required. -/
def PutCharBootProtected (before : State) (point : Address) : Prop :=
  31744 ≤ point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+((before.regs .sp).toNat-6) ∨ 31744+(before.regs .sp).toNat≤point.toNat)

/-- Independent teletype firmware ABI obligations on a real INT-entered
state and actual firmware exit. Saved return bytes and stack are protected;
status flags may change, but the actual saved control bits must restore DF/IF/TF.
No Lisp/token/output word or desired CPU return state appears in this frame. -/
structure PutCharFirmwareFrame (before exited : State) (image : Word) : Prop where
  returned : BiosReturnFrame (interruptData before (BitVec.ofNat 8 16) 2 image) exited
  registers : ∀ reg, reg ≠ .sp →
    exited.regs reg=(interruptData before (BitVec.ofNat 8 16) 2 image).regs reg
  segments : ∀ segment, segment ≠ .cs → exited.segments segment=before.segments segment
  direction : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).direction=before.flags.direction
  interrupt : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).interrupt=before.flags.interrupt
  trap : (flagsOfWord (loadWord exited .ss (exited.regs .sp+4))).trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point →
    exited.memory point=(interruptData before (BitVec.ofNat 8 16) 2 image).memory point

structure PutCharBiosPost (before out : State) (request : TeletypeRequest) (world after : BiosWorld) : Prop where
  entry : out.ip=153
  request : request=teletypeRequest before
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++[request]
  stack : out.regs .sp=before.regs .sp
  registers : out.regs=before.regs
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point

/-- Actual decoded INT151, firmware Steps and IRET with a teletype service
observation derive request bytes, append order and return153. The independent
ABI preserves AX and other caller registers, saved control bits and protected
interpreter bytes. This is a conditional theorem for a selected serviced run,
not a proof of physical firmware termination or arbitrary BIOS behavior. -/
theorem put_char_bios_call_execution {before exited : State} {image : Word} {firmwareCount : Nat}
    {request : TeletypeRequest} {world after : BiosWorld}
    (layout : InterruptLayout before) (entry : before.ip=151) (valid : FlagsImage before.flags image)
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 16),2))
    (firmware : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
    (service : BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world after (.teletype request))
    (abi : PutCharFirmwareFrame before exited image) :
    BiosMachineCall (firmwareCount+2) before (iretData exited) world after (.teletype request) ∧
      ArchitectureCore.Steps (firmwareCount+2) before (iretData exited) ∧
      BiosExecution (firmwareCount+2) before (iretData exited) world after [.teletype request] ∧
      PutCharBiosPost before (iretData exited) request world after := by
  have call : BiosMachineCall (firmwareCount+2) before (iretData exited) world after (.teletype request) :=
    .run decoded valid firmware returned service (by change BitVec.ofNat 8 16=BitVec.ofNat 8 16; rfl)
  have bios : BiosExecution (firmwareCount+2) before (iretData exited) world after [.teletype request] := by
    simpa only [Nat.add_zero] using BiosExecution.service call (BiosExecution.zero (iretData exited) after)
  have cpuReturn := bios_iret_return layout (BitVec.ofNat 8 16) 2 image abi.returned
  have observation := bios_teletype_observation service
  have requestFrame : teletypeRequest (interruptData before (BitVec.ofNat 8 16) 2 image)=teletypeRequest before := by
    unfold teletypeRequest
    congr 1
    · change BitVec.ofNat 8 (((interruptData before (BitVec.ofNat 8 16) 2 image).regs .ax).toNat/1)=_
      rw [interruptData_register_frame before _ 2 image .ax (by decide)]
    · change BitVec.ofNat 8 (((interruptData before (BitVec.ofNat 8 16) 2 image).regs .bx).toNat/256)=_
      rw [interruptData_register_frame before _ 2 image .bx (by decide)]
    · change BitVec.ofNat 8 (((interruptData before (BitVec.ofNat 8 16) 2 image).regs .bx).toNat/1)=_
      rw [interruptData_register_frame before _ 2 image .bx (by decide)]
  have registers : (iretData exited).regs=before.regs := by
    funext reg
    by_cases stack : reg=.sp
    · subst reg
      exact cpuReturn.2.2.1
    · exact (cpuReturn.2.2.2.2.1 reg stack).trans
        ((abi.registers reg stack).trans (interruptData_register_frame before _ 2 image reg stack))
  have segments : (iretData exited).segments=before.segments := by
    funext segment
    by_cases cs : segment=.cs
    · subst segment
      exact cpuReturn.2.1
    · exact (cpuReturn.2.2.2.2.2.1 segment cs).trans (abi.segments segment cs)
  have bytes : ∀ point : Address, PutCharBootProtected before point → (iretData exited).memory point=before.memory point := by
    intro point protected
    exact (abi.bytes point protected).trans (interrupt_byte_frame layout (BitVec.ofNat 8 16) 2 image protected.2.2)
  have flags := cpuReturn.2.2.2.1
  have post : PutCharBiosPost before (iretData exited) request world after :=
    ⟨by rw [cpuReturn.1,entry]; rfl,observation.1.trans requestFrame,observation.2.1,observation.2.2,cpuReturn.2.2.1,registers,segments,
      by rw [flags]; exact abi.direction,by rw [flags]; exact abi.interrupt,by rw [flags]; exact abi.trap,bytes⟩
  exact ⟨call,bios_execution_steps bios,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_bios_call_execution
