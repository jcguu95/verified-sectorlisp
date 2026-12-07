import SectorLisp.X86.PutCharCrUntil
import SectorLisp.X86.PutCharBoundedUntil

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Full actual CR/LF inversion beyond the token-reader118 endpoint. A generic
stack ceiling excludes the chosen operational stop at each real instruction
input; actual BIOS return, MOV, dispatch and LF frames derive all intermediate
SP bounds. Both finite handler bodies, AF choices, event order, original count
and guarded tail remain those extracted from the same observed execution.
The whole PutChar caller boundary will derive excluded from SP arithmetic. -/
theorem put_char_bounded_until_cr_prefix {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+6+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionUntil halt remaining (putCharLfStart auxiliary video.exited) out video.after after tailEvents ∧
      PutCharCrPrefixPost st (putCharLfStart auxiliary video.exited) video.request world video.after := by
  obtain ⟨video,videoCount,videoEvents,videoEqual,eventList,videoTail,videoPost,videoCode⟩ :=
    put_char_bounded_until_entry_witness code entry bounded excluded layout cs assumption run
  have afterCr : readByteReg (iretData video.exited) .al=BitVec.ofNat 8 13 :=
    (put_char_trace_character videoPost).trans cr
  have requestSp : (putCharRequestState st).regs .sp=st.regs .sp :=
    (put_char_request_frame st).2.2.2.2.2 .sp (by decide)
  have videoBound : ((iretData video.exited).regs .sp).toNat≤ceiling := by
    rw [videoPost.stack,requestSp]
    exact bounded
  obtain ⟨dispatchCount,dispatchEqual,dispatchTail,dispatchCode,dispatchPost⟩ :=
    put_char_bounded_until_dispatch videoCode videoPost.entry videoBound excluded videoTail
  have lfIp : (putCharDispatch (iretData video.exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatchPost.entry
  obtain ⟨auxiliary,remaining,lfEqual,tail,lfEntry,lfCode⟩ :=
    put_char_bounded_until_lf dispatchCode lfIp
      (by rw [dispatchPost.registers]; exact videoBound) excluded dispatchTail
  change BiosExecutionUntil halt remaining (putCharLfStart auxiliary video.exited) out video.after after videoEvents at tail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_prefix_execution code entry cs requestLayout cr video.valid video.firmware video.returned video.service video.abi auxiliary
  exact ⟨video,auxiliary,remaining,videoEvents,by omega,eventList,tail,full.2.2⟩

theorem put_char_bounded_until_cr {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (secondAssumption : ∀ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=first.firmwareCount+second.firmwareCount+13+remaining ∧
      events=.teletype first.request::.teletype second.request::tailEvents ∧
      BiosExecutionUntil halt remaining (putCharReturn (iretData second.exited)) out second.after after tailEvents ∧
      PutCharCrPost st (putCharReturn (iretData second.exited)) (putCharLfStart auxiliary first.exited)
        first.request second.request world second.after := by
  obtain ⟨first,auxiliary,lfCount,lfEvents,firstEqual,firstEvents,lfTail,lfPost⟩ :=
    put_char_bounded_until_cr_prefix code entry bounded excluded layout cs cr firstAssumption run
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun lfPost.segments .ss).trans layout.ss,
      by rw [lfPost.stack]; exact layout.lower,by rw [lfPost.stack]; exact layout.upper⟩
  have lfCs := (congrFun lfPost.segments .cs).trans cs
  obtain ⟨second,secondCount,tailEvents,secondEqual,secondEvents,secondTail,secondPost,secondCode⟩ :=
    put_char_bounded_until_entry_witness lfPost.code lfPost.entry
      (by rw [lfPost.stack]; exact bounded) excluded lfLayout lfCs (secondAssumption first auxiliary) lfTail
  have echoedLf : readByteReg (iretData second.exited) .al=BitVec.ofNat 8 10 :=
    (put_char_trace_character secondPost).trans lfPost.character
  have notCr : readByteReg (iretData second.exited) .al≠BitVec.ofNat 8 13 := by rw [echoedLf]; decide
  have secondRequestSp : (putCharRequestState (putCharLfStart auxiliary first.exited)).regs .sp=
      (putCharLfStart auxiliary first.exited).regs .sp :=
    (put_char_request_frame (putCharLfStart auxiliary first.exited)).2.2.2.2.2 .sp (by decide)
  have secondBound : ((iretData second.exited).regs .sp).toNat≤ceiling := by
    rw [secondPost.stack,secondRequestSp,lfPost.stack]
    exact bounded
  obtain ⟨remaining,returnEqual,tail,returnCode,returnPost⟩ :=
    put_char_bounded_until_return secondCode secondPost.entry secondBound excluded notCr secondTail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_execution code entry cs requestLayout cr first.valid first.firmware first.returned first.service first.abi
    auxiliary second.valid second.firmware second.returned second.service second.abi
  refine ⟨first,auxiliary,second,remaining,tailEvents,by omega,?_,tail,full.2.2⟩
  rw [firstEvents,secondEvents]

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_bounded_until_cr_prefix
#print axioms SectorLisp.X86.put_char_bounded_until_cr
