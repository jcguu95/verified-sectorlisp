import SectorLisp.X86.GetTokenCallerEchoPrelude
import SectorLisp.X86.PutCharCallerEntry
import SectorLisp.X86.PutCharCallerTail
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.GetTokenEchoSingle

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Complete actual non-CR echo100→105 extraction before READ caller return.
The same firmware and CPU suffix derive the full cache/token/heap/table/caller
frame and guarded prefix; returned SPorig−2 excludes early READ return.
No successful endpoint118, echo witness or desired output state is assumed.
The CR path remains covered separately, rather than globally excluded. -/
theorem get_token_caller_until_echo_single {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+9+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (video.firmwareCount+9)
        st (putCharReturn (iretData video.exited)) world video.after [.teletype video.request] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharReturn (iretData video.exited)) out video.after after tailEvents ∧
      GetTokenEchoSinglePost semantic st (putCharReturn (iretData video.exited)) scratch token records finish ∧
      (putCharReturn (iretData video.exited)).regs .sp=original.regs .sp-2 ∧
      ¬getObjectScanOrCaller original (putCharReturn (iretData video.exited)) := by
  obtain ⟨echoCount,echoEqual,echoPrefix,echoTail,echoRep,echoToken,echoSymbols,echoCode,echoIp,echoStack,echoWord⟩ :=
    get_token_caller_until_echo_prelude rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate stack run
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  obtain ⟨video,videoCount,tailEvents,videoEqual,eventList,videoPrefix,videoTail,videoPost,videoCode,videoStack,videoActive⟩ :=
    put_char_caller_until_entry_witness (depth := 4) echoCode echoIp layout echoCs (by decide) echoStack assumption echoTail
  have echoed : readByteReg (iretData video.exited) .al=readByteReg st .al := by
    rw [put_char_trace_character videoPost]
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
    rfl
  have videoNotCr : readByteReg (iretData video.exited) .al≠BitVec.ofNat 8 13 := by rw [echoed]; exact notCr
  obtain ⟨remaining,returnEqual,returnPrefix,tail,returnCode,returnPost,returnStack,returnActive⟩ :=
    put_char_caller_until_return (depth := 4) videoCode videoPost.entry (by decide) videoStack (by decide) videoNotCr videoTail
  have full := get_token_echo_single_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate notCr
    video.valid video.firmware video.returned video.service video.abi
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (video.firmwareCount+9)
      st (putCharReturn (iretData video.exited)) world video.after [.teletype video.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      bios_prefix_append echoPrefix (bios_prefix_append videoPrefix returnPrefix)
  have afterStack : (putCharReturn (iretData video.exited)).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  have afterActive := get_object_internal_marker_active (depth := 2) full.2.2.entry (by decide) (by decide) afterStack
  exact ⟨video,remaining,tailEvents,by omega,eventList,prefixRun,tail,full.2.2,afterStack,afterActive⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_echo_single
