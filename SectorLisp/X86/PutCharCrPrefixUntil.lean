import SectorLisp.X86.PutCharUntilEntry
import SectorLisp.X86.PutCharUntilTail
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.PutCharCrPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Invert the actual first CR output and CMP/JE/XOR sequence back to LF149.
The original first-stop trace supplies firmware, request and XOR AF. Applying the
proved CR prefix to those same witnesses gives the complete LF/caller frame,
while retaining the original remaining first-stop trace for the second video call. -/
theorem put_char_until_cr_prefix {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (stop : out.ip=118)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+6+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionUntil halt remaining (putCharLfStart auxiliary video.exited) out video.after after tailEvents ∧
      PutCharCrPrefixPost st (putCharLfStart auxiliary video.exited) video.request world video.after := by
  obtain ⟨video,videoCount,videoEvents,videoEqual,eventList,videoTail,videoPost,videoCode⟩ :=
    put_char_until_entry_witness code entry stop layout cs assumption run
  have afterCr : readByteReg (iretData video.exited) .al=BitVec.ofNat 8 13 :=
    (put_char_trace_character videoPost).trans cr
  obtain ⟨dispatchCount,dispatchEqual,dispatchTail,dispatchCode,dispatchPost⟩ :=
    put_char_until_dispatch videoCode videoPost.entry stop videoTail
  have lfIp : (putCharDispatch (iretData video.exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatchPost.entry
  obtain ⟨auxiliary,remaining,lfEqual,tail,lfEntry,lfCode⟩ :=
    put_char_until_lf dispatchCode lfIp stop dispatchTail
  change BiosExecutionUntil halt remaining (putCharLfStart auxiliary video.exited) out video.after after videoEvents at tail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_prefix_execution code entry cs requestLayout cr video.valid video.firmware video.returned video.service video.abi auxiliary
  exact ⟨video,auxiliary,remaining,videoEvents,by omega,eventList,tail,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_until_cr_prefix
