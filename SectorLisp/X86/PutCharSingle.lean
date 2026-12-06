import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames
import SectorLisp.X86.PutCharReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure PutCharSinglePost (before out : State) (requestData : TeletypeRequest) (world after : BiosWorld) : Prop where
  request : requestData=teletypeRequest before
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++[requestData]
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  accumulator : out.regs .ax=before.regs .dx
  lookahead : out.regs .dx=(putCharRequestState before).regs .ax
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point

/-- Complete non-CR PutChar149 path with an actual finite firmware witness,
independent service ABI, decoded INT and IRET. The count includes MOV, INT,
all firmware instructions, IRET and the four-instruction return suffix.
CR is handled by the separate two-service composition, not excluded globally. -/
theorem put_char_single_execution {st exited : State} {image : Word} {firmwareCount : Nat}
    {request : TeletypeRequest} {world after : BiosWorld}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (cs : st.segments .cs=0x7c0)
    (layout : InterruptLayout (putCharRequestState st))
    (notCr : readByteReg st .al ≠ BitVec.ofNat 8 13)
    (valid : FlagsImage (putCharRequestState st).flags image)
    (firmware : ArchitectureCore.Steps firmwareCount
      (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 image) exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
    (service : BiosService (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 image)
      exited world after (.teletype request))
    (abi : PutCharFirmwareFrame (putCharRequestState st) exited image) :
    ArchitectureCore.Steps (firmwareCount+7) st (putCharReturn (iretData exited)) ∧
      BiosExecution (firmwareCount+7) st (putCharReturn (iretData exited)) world after [.teletype request] ∧
      PutCharSinglePost st (putCharReturn (iretData exited)) request world after := by
  have start := put_char_entry_execution code entry world
  have moved := put_char_request_frame st
  have requestDecoded := put_char_interrupt_request code entry
  have call := put_char_bios_call_execution layout start.2.2.1 valid requestDecoded.1 firmware returned service abi
  have biosPost := call.2.2.2
  have afterCode := put_char_bios_code layout biosPost start.2.2.2.1 cs
  have afterNotCr : readByteReg (iretData exited) .al ≠ BitVec.ofNat 8 13 := by
    have low : readByteReg (putCharRequestState st) .al=readByteReg st .al := by
      exact readByteReg_write_paired st .ah _
    unfold readByteReg
    rw [biosPost.registers]
    change readByteReg (putCharRequestState st) .al ≠ BitVec.ofNat 8 13
    rw [low]
    exact notCr
  have tail := put_char_return_execution afterCode biosPost.entry afterNotCr after
  have tailPost := tail.2.2.2.1
  have combined := bios_execution_append (bios_execution_append start.2.1 call.2.2.1) tail.2.1
  have run : BiosExecution (firmwareCount+7) st (putCharReturn (iretData exited)) world after [.teletype request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined
  have oldCaller : loadWord (iretData exited) .ss ((iretData exited).regs .sp)=
      loadWord st .ss (st.regs .sp) := by
    rw [biosPost.stack]
    have upper := layout.upper
    have frame := put_char_bios_caller_word layout biosPost
      (offset := (putCharRequestState st).regs .sp) (by omega) upper
    exact frame
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      (putCharReturn (iretData exited)).regs reg=st.regs reg := by
    intro reg notAx notDx notSp
    exact (tailPost.registers reg notAx notDx notSp).trans
      ((congrFun biosPost.registers reg).trans (moved.2.2.2.2.2 reg notAx))
  have bytes : ∀ point : Address, PutCharBootProtected st point →
      (putCharReturn (iretData exited)).memory point=st.memory point := by
    intro point protection
    rw [tailPost.memory]
    exact biosPost.bytes point protection
  have post : PutCharSinglePost st (putCharReturn (iretData exited)) request world after :=
    ⟨biosPost.request.trans moved.2.1,biosPost.queue,biosPost.teletype,
      tailPost.returned.trans oldCaller,
      by rw [tailPost.stack,biosPost.stack]; rfl,
      by rw [tailPost.accumulator,biosPost.registers]; exact moved.2.2.2.2.2 .dx (by decide),
      by rw [tailPost.lookahead,biosPost.registers],tail.2.2.1,
      tailPost.segments.trans (biosPost.segments.trans moved.2.2.2.1),registers,
      tailPost.direction.trans (biosPost.direction.trans (congrArg (fun f => f.direction) moved.2.2.2.2.1)),
      tailPost.interrupt.trans (biosPost.interrupt.trans (congrArg (fun f => f.interrupt) moved.2.2.2.2.1)),
      tailPost.trap.trans (biosPost.trap.trans (congrArg (fun f => f.trap) moved.2.2.2.2.1)),bytes⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_single_execution
