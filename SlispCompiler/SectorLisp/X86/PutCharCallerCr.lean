import SectorLisp.X86.PutCharCallerCrPrefix
import SectorLisp.X86.PutCharCr

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Complete actual CR/LF two-service return before a READ caller marker.
Both finite firmware bodies and the intervening XOR AF come from the SAME
trace, retaining events/world/guards and full actual RAM/CPU return frame.
No supplied endpoint118 or replacement echo execution is assumed. -/
theorem put_char_caller_until_cr {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (bounded : depth<65534) (saved : 2≤depth)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (secondAssumption : ∀ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (first : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=first.firmwareCount+second.firmwareCount+13+remaining ∧
      events=.teletype first.request::.teletype second.request::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (first.firmwareCount+second.firmwareCount+13)
        st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharReturn (iretData second.exited)) out second.after after tailEvents ∧
      PutCharCrPost st (putCharReturn (iretData second.exited)) (putCharLfStart auxiliary first.exited)
        first.request second.request world second.after ∧
      (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) ∧
      ¬internCallerBoundary original (putCharReturn (iretData second.exited)) := by
  obtain ⟨first,auxiliary,lfCount,lfEvents,firstEqual,firstEvents,firstPrefix,lfTail,lfPost,lfStack⟩ :=
    put_char_caller_until_cr_prefix (depth := depth) code entry bounded stack layout cs cr firstAssumption run
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun lfPost.segments .ss).trans layout.ss,
      by rw [lfPost.stack]; exact layout.lower,by rw [lfPost.stack]; exact layout.upper⟩
  have lfCs := (congrFun lfPost.segments .cs).trans cs
  obtain ⟨second,secondCount,tailEvents,secondEqual,secondEvents,secondPrefix,secondTail,secondPost,secondCode,secondStack,secondActive⟩ :=
    put_char_caller_until_entry_witness (depth := depth) lfPost.code lfPost.entry lfLayout lfCs bounded lfStack
      (secondAssumption first auxiliary) lfTail
  have echoedLf : readByteReg (iretData second.exited) .al=BitVec.ofNat 8 10 :=
    (put_char_trace_character secondPost).trans lfPost.character
  have notCr : readByteReg (iretData second.exited) .al≠BitVec.ofNat 8 13 := by rw [echoedLf]; decide
  obtain ⟨remaining,returnEqual,returnPrefix,tail,returnCode,returnPost,returnStack,returnActive⟩ :=
    put_char_caller_until_return (depth := depth) secondCode secondPost.entry bounded secondStack saved notCr secondTail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_execution code entry cs requestLayout cr first.valid first.firmware first.returned first.service first.abi
    auxiliary second.valid second.firmware second.returned second.service second.abi
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (first.firmwareCount+second.firmwareCount+13)
      st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_nil] using
      bios_prefix_append firstPrefix (bios_prefix_append secondPrefix returnPrefix)
  refine ⟨first,auxiliary,second,remaining,tailEvents,by omega,?_,prefixRun,tail,full.2.2,returnStack,returnActive⟩
  rw [firstEvents,secondEvents]

end SectorLisp.X86
#print axioms SectorLisp.X86.put_char_caller_until_cr
