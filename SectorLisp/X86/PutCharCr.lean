import SectorLisp.X86.PutCharCrPrefix
import SectorLisp.X86.PutCharSingle

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure PutCharCrPost (before out lfStart : State) (crRequest lfRequest : TeletypeRequest)
    (world after : BiosWorld) : Prop where
  firstRequest : crRequest=teletypeRequest before
  secondRequest : lfRequest={teletypeRequest before with character := BitVec.ofNat 8 10}
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++[crRequest,lfRequest]
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  accumulator : out.regs .ax=before.regs .dx
  lookahead : out.regs .dx=(putCharRequestState lfStart).regs .ax
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point

/-- Complete CR PutChar149 executes two actual firmware services separated
by the pinned CMP/JE/XOR loop. LF/page/color and the original caller return are
derived, not supplied as desired outputs. Both finite firmware witnesses and
independent ABIs remain explicit environment conditions. AF is arbitrary.
The total is firmwareOne+firmwareTwo+13 actual architectural instructions. -/
theorem put_char_cr_execution {st exitedOne exitedTwo : State} {imageOne imageTwo : Word}
    {firmwareOne firmwareTwo : Nat} {crRequest lfRequest : TeletypeRequest} {world middle after : BiosWorld}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (cs : st.segments .cs=0x7c0)
    (layout : InterruptLayout (putCharRequestState st)) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (validOne : FlagsImage (putCharRequestState st).flags imageOne)
    (firmwareFirst : ArchitectureCore.Steps firmwareOne
      (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 imageOne) exitedOne)
    (returnedOne : ArchitectureCore.decode (fetch exitedOne)=some (.iret,1))
    (serviceOne : BiosService (interruptData (putCharRequestState st) (BitVec.ofNat 8 16) 2 imageOne)
      exitedOne world middle (.teletype crRequest))
    (abiOne : PutCharFirmwareFrame (putCharRequestState st) exitedOne imageOne)
    (auxiliary : Bool)
    (validTwo : FlagsImage (putCharRequestState (putCharLfStart auxiliary exitedOne)).flags imageTwo)
    (firmwareSecond : ArchitectureCore.Steps firmwareTwo
      (interruptData (putCharRequestState (putCharLfStart auxiliary exitedOne)) (BitVec.ofNat 8 16) 2 imageTwo) exitedTwo)
    (returnedTwo : ArchitectureCore.decode (fetch exitedTwo)=some (.iret,1))
    (serviceTwo : BiosService
      (interruptData (putCharRequestState (putCharLfStart auxiliary exitedOne)) (BitVec.ofNat 8 16) 2 imageTwo)
      exitedTwo middle after (.teletype lfRequest))
    (abiTwo : PutCharFirmwareFrame (putCharRequestState (putCharLfStart auxiliary exitedOne)) exitedTwo imageTwo) :
    ArchitectureCore.Steps (firmwareOne+firmwareTwo+13) st (putCharReturn (iretData exitedTwo)) ∧
      BiosExecution (firmwareOne+firmwareTwo+13) st (putCharReturn (iretData exitedTwo)) world after
        [.teletype crRequest,.teletype lfRequest] ∧
      PutCharCrPost st (putCharReturn (iretData exitedTwo)) (putCharLfStart auxiliary exitedOne) crRequest lfRequest world after := by
  have first := put_char_cr_prefix_execution code entry cs layout cr validOne firmwareFirst returnedOne serviceOne abiOne auxiliary
  have prefixPost := first.2.2
  have secondLayout : InterruptLayout (putCharRequestState (putCharLfStart auxiliary exitedOne)) := by
    refine ⟨?_,?_,?_⟩
    · change (putCharLfStart auxiliary exitedOne).segments .ss=0x7c0
      rw [prefixPost.segments]
      exact layout.ss
    · change 518≤((putCharLfStart auxiliary exitedOne).regs .sp).toNat
      rw [prefixPost.stack]
      exact layout.lower
    · change ((putCharLfStart auxiliary exitedOne).regs .sp).toNat+1<32768
      rw [prefixPost.stack]
      exact layout.upper
  have lfNotCr : readByteReg (putCharLfStart auxiliary exitedOne) .al ≠ BitVec.ofNat 8 13 := by
    rw [prefixPost.character]
    decide
  have lfCs : (putCharLfStart auxiliary exitedOne).segments .cs=0x7c0 := by rw [prefixPost.segments]; exact cs
  have second := put_char_single_execution prefixPost.code prefixPost.entry lfCs secondLayout lfNotCr
    validTwo firmwareSecond returnedTwo serviceTwo abiTwo
  have secondPost := second.2.2
  have combined := bios_execution_append first.2.1 second.2.1
  have run : BiosExecution (firmwareOne+firmwareTwo+13) st (putCharReturn (iretData exitedTwo)) world after
      [.teletype crRequest,.teletype lfRequest] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined
  have lfRequestCorrect : lfRequest={teletypeRequest st with character := BitVec.ofNat 8 10} := by
    rw [secondPost.request]
    unfold teletypeRequest
    congr 1
    · exact prefixPost.character
    · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [prefixPost.registers .bx (by decide)]
    · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [prefixPost.registers .bx (by decide)]
  have oldCaller : loadWord (putCharLfStart auxiliary exitedOne) .ss ((putCharLfStart auxiliary exitedOne).regs .sp)=
      loadWord st .ss (st.regs .sp) := by
    rw [prefixPost.stack]
    exact prefixPost.callerWords (st.regs .sp) (by omega) layout.upper
  have bytes : ∀ point : Address, PutCharBootProtected st point → (putCharReturn (iretData exitedTwo)).memory point=st.memory point := by
    intro point protection
    have transported : PutCharBootProtected (putCharLfStart auxiliary exitedOne) point := by
      unfold PutCharBootProtected
      rw [prefixPost.stack]
      exact protection
    exact (secondPost.bytes point transported).trans (prefixPost.bytes point protection)
  have post : PutCharCrPost st (putCharReturn (iretData exitedTwo)) (putCharLfStart auxiliary exitedOne) crRequest lfRequest world after :=
    ⟨prefixPost.request,lfRequestCorrect,secondPost.queue.trans prefixPost.queue,
      by rw [secondPost.teletype,prefixPost.teletype]; simp only [List.append_assoc,List.cons_append,List.nil_append],
      secondPost.returned.trans oldCaller,by rw [secondPost.stack,prefixPost.stack],
      secondPost.accumulator.trans (prefixPost.registers .dx (by decide)),secondPost.lookahead,secondPost.code,
      secondPost.segments.trans prefixPost.segments,
      (fun reg notAx notDx notSp => (secondPost.registers reg notAx notDx notSp).trans (prefixPost.registers reg notAx)),
      secondPost.direction.trans prefixPost.direction,secondPost.interrupt.trans prefixPost.interrupt,
      secondPost.trap.trans prefixPost.trap,bytes⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_cr_execution
