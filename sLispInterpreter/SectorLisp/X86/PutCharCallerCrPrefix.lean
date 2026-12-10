import SectorLisp.X86.PutCharCallerEntry
import SectorLisp.X86.PutCharCallerTail
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.PutCharCrPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Actual first CR service and CMP/JE/XOR back to LF149 before a READ
caller return. The same firmware and AF are extracted; local internal SP
and decoded IP guards replace the successful endpoint118 premise. -/
theorem put_char_caller_until_cr_prefix {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=149) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (layout : InterruptLayout st) (cs : st.segments .cs=0x7c0) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState st) world)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState st) world) (auxiliary : Bool) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+6+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (video.firmwareCount+6)
        st (putCharLfStart auxiliary video.exited) world video.after [.teletype video.request] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharLfStart auxiliary video.exited) out video.after after tailEvents ∧
      PutCharCrPrefixPost st (putCharLfStart auxiliary video.exited) video.request world video.after ∧
      (putCharLfStart auxiliary video.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := by
  obtain ⟨video,videoCount,videoEvents,videoEqual,eventList,videoPrefix,videoTail,videoPost,videoCode,videoStack,videoActive⟩ :=
    put_char_caller_until_entry_witness (depth := depth) code entry layout cs bounded stack assumption run
  have afterCr : readByteReg (iretData video.exited) .al=BitVec.ofNat 8 13 :=
    (put_char_trace_character videoPost).trans cr
  obtain ⟨dispatchCount,dispatchEqual,dispatchPrefix,dispatchTail,dispatchCode,dispatchPost⟩ :=
    put_char_caller_until_dispatch (depth := depth) videoCode videoPost.entry bounded videoStack videoTail
  have lfIp : (putCharDispatch (iretData video.exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatchPost.entry
  have dispatchStack : (putCharDispatch (iretData video.exited)).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    (congrFun dispatchPost.registers .sp).trans videoStack
  obtain ⟨auxiliary,remaining,lfEqual,lfPrefix,tail,lfEntry,lfCode⟩ :=
    put_char_caller_until_lf (depth := depth) dispatchCode lfIp bounded dispatchStack dispatchTail
  change BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharLfStart auxiliary video.exited) out video.after after videoEvents at tail
  have moved := put_char_request_frame st
  have requestLayout : InterruptLayout (putCharRequestState st) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩
  have full := put_char_cr_prefix_execution code entry cs requestLayout cr video.valid video.firmware video.returned video.service video.abi auxiliary
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (video.firmwareCount+6)
      st (putCharLfStart auxiliary video.exited) world video.after [.teletype video.request] := by
    simpa [putCharLfStart,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_nil] using
      bios_prefix_append videoPrefix (bios_prefix_append dispatchPrefix lfPrefix)
  exact ⟨video,auxiliary,remaining,videoEvents,by omega,eventList,prefixRun,tail,full.2.2,full.2.2.stack.trans stack⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.put_char_caller_until_cr_prefix
