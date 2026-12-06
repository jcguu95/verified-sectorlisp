import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames
import SectorLisp.X86.PutCharDispatch
import SectorLisp.X86.PutLf

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def putCharLfStart (auxiliary : Bool) (exited : State) := putLfState auxiliary (putCharDispatch (iretData exited))

structure PutCharCrPrefixPost (before out : State) (requestData : TeletypeRequest) (world after : BiosWorld) : Prop where
  entry : out.ip=149
  character : readByteReg out .al=BitVec.ofNat 8 10
  request : requestData=teletypeRequest before
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++[requestData]
  code : RuntimeCodeLoaded out
  stack : out.regs .sp=before.regs .sp
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- First CR service and the true CMP/JE/XOR path return to PutChar149 with
AL=LF. The first request is the original CR and its actual BH/BL. The second
service is not assumed here; all CPU counts and AF choice remain explicit. -/
theorem put_char_cr_prefix_execution {st exited : State} {image : Word} {firmwareCount : Nat}
    {request : TeletypeRequest} {world after : BiosWorld}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (cs : st.segments .cs=0x7c0)
    (layout : InterruptLayout (putCharRequestState st)) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (valid : FlagsImage (putCharRequestState st).flags image)
    (firmware : ArchitectureCore.Steps firmwareCount
      (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 image) exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
    (service : BiosService (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 image)
      exited world after (.teletype request))
    (abi : PutCharFirmwareFrame (putCharRequestState st) exited image) (auxiliary : Bool) :
    ArchitectureCore.Steps (firmwareCount+6) st (putCharLfStart auxiliary exited) ∧
      BiosExecution (firmwareCount+6) st (putCharLfStart auxiliary exited) world after [.teletype request] ∧
      PutCharCrPrefixPost st (putCharLfStart auxiliary exited) request world after := by
  have start := put_char_entry_execution code entry world
  have moved := put_char_request_frame st
  have requestDecoded := put_char_interrupt_request code entry
  have call := put_char_bios_call_execution layout start.2.2.1 valid requestDecoded.1 firmware returned service abi
  have biosPost := call.2.2.2
  have afterCode := put_char_bios_code layout biosPost start.2.2.2.1 cs
  have afterCr : readByteReg (iretData exited) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [biosPost.registers]
    exact (readByteReg_write_paired st .ah _).trans cr
  have dispatch := put_char_dispatch_execution afterCode biosPost.entry after
  have dispatchPost := dispatch.2.2.2.1
  have lfIp : (putCharDispatch (iretData exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatchPost.entry
  have lfCr : readByteReg (putCharDispatch (iretData exited)) .al=BitVec.ofNat 8 13 := by
    unfold readByteReg
    rw [dispatchPost.registers]
    exact afterCr
  have lf := (put_lf_execution dispatch.2.2.1 lfIp after).1 auxiliary
  have lfFrame := put_lf_frame (putCharDispatch (iretData exited)) auxiliary
  have combined := bios_execution_append (bios_execution_append (bios_execution_append start.2.1 call.2.2.1) dispatch.2.1) lf.2.1
  have run : BiosExecution (firmwareCount+6) st (putCharLfStart auxiliary exited) world after [.teletype request] := by
    simpa [putCharLfStart,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined
  have registers : ∀ reg, reg ≠ .ax → (putCharLfStart auxiliary exited).regs reg=st.regs reg := by
    intro reg apart
    exact (lfFrame.2.2.1 reg apart).trans ((congrFun dispatchPost.registers reg).trans
      ((congrFun biosPost.registers reg).trans (moved.2.2.2.2.2 reg apart)))
  have memory : (putCharLfStart auxiliary exited).memory=(iretData exited).memory :=
    lfFrame.1.trans dispatchPost.memory
  have segments : (putCharLfStart auxiliary exited).segments=st.segments :=
    lfFrame.2.1.trans (dispatchPost.segments.trans (biosPost.segments.trans moved.2.2.2.1))
  have callerWords : ∀ offset : Word, (st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (putCharLfStart auxiliary exited) .ss offset=loadWord st .ss offset := by
    intro offset above bound
    unfold loadWord
    rw [memory,segments]
    have frame := put_char_bios_caller_word layout biosPost above bound
    simpa only [loadWord,biosPost.segments,moved.2.2.1,moved.2.2.2.1] using frame
  have post : PutCharCrPrefixPost st (putCharLfStart auxiliary exited) request world after :=
    ⟨lf.2.2.1,(put_lf_character auxiliary lfCr).1,biosPost.request.trans moved.2.1,
      biosPost.queue,biosPost.teletype,lf.2.2.2,registers .sp (by decide),segments,registers,
      lfFrame.2.2.2.1.trans (dispatchPost.direction.trans (biosPost.direction.trans (congrArg (fun f => f.direction) moved.2.2.2.2.1))),
      lfFrame.2.2.2.2.1.trans (dispatchPost.interrupt.trans (biosPost.interrupt.trans (congrArg (fun f => f.interrupt) moved.2.2.2.2.1))),
      lfFrame.2.2.2.2.2.1.trans (dispatchPost.trap.trans (biosPost.trap.trans (congrArg (fun f => f.trap) moved.2.2.2.2.1))),
      by intro point protection; rw [memory]; exact biosPost.bytes point protection,callerWords⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_cr_prefix_execution
