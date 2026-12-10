import SectorLisp.X86.PutCharCrPrefixUntil
import SectorLisp.X86.PutCharCr

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Invert both actual CR/LF BIOS calls and RET from a first-stop execution.
Second-call ABI is required only at states computed from actual finite first
witnesses and permitted XOR AF choices. It supplies no token/echo output.
All firmware bodies, requests, count and remaining first-stop trace stay the originals. -/
theorem put_char_until_cr {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (stop : out.ip=118)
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
    put_char_until_cr_prefix code entry stop layout cs cr firstAssumption run
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun lfPost.segments .ss).trans layout.ss,
      by rw [lfPost.stack]; exact layout.lower,by rw [lfPost.stack]; exact layout.upper⟩
  have lfCs := (congrFun lfPost.segments .cs).trans cs
  obtain ⟨second,secondCount,tailEvents,secondEqual,secondEvents,secondTail,secondPost,secondCode⟩ :=
    put_char_until_entry_witness lfPost.code lfPost.entry stop lfLayout lfCs (secondAssumption first auxiliary) lfTail
  have echoedLf : readByteReg (iretData second.exited) .al=BitVec.ofNat 8 10 :=
    (put_char_trace_character secondPost).trans lfPost.character
  have notCr : readByteReg (iretData second.exited) .al≠BitVec.ofNat 8 13 := by rw [echoedLf]; decide
  obtain ⟨remaining,returnEqual,tail,returnCode,returnPost⟩ :=
    put_char_until_return secondCode secondPost.entry stop notCr secondTail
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

#print axioms SectorLisp.X86.put_char_until_cr
