import SectorLisp.X86.GetTokenEchoUntilPrelude
import SectorLisp.X86.PutCharUntilEntry
import SectorLisp.X86.PutCharUntilTail
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.GetTokenEchoSingle

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Invert the complete non-CR100→105 echo prefix of a first-stop annotated run.
The actual CALL, video firmware and RET determine the witness and remaining first-stop
trace. The same extracted firmware is passed to the proved full echo leaf,
which derives cache, characters and all resource/caller frames. -/
theorem get_token_until_echo_single {semantic : AssemblyLisp.EvalState} {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stop : out.ip=118)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (video : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=video.firmwareCount+9+remaining ∧ events=.teletype video.request::tailEvents ∧
      BiosExecutionUntil halt remaining (putCharReturn (iretData video.exited)) out video.after after tailEvents ∧
      GetTokenEchoSinglePost semantic st (putCharReturn (iretData video.exited)) scratch token records finish := by
  obtain ⟨echoCount,echoEqual,echoTail,echoHeap,echoCode,echoIp,echoWord⟩ :=
    get_token_until_echo_prelude rep.heap code entry stop cs ss (by omega) upper run
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  obtain ⟨video,videoCount,tailEvents,videoEqual,eventList,videoTail,videoPost,videoCode⟩ :=
    put_char_until_entry_witness echoCode echoIp stop layout echoCs assumption echoTail
  have echoed : readByteReg (iretData video.exited) .al=readByteReg st .al := by
    rw [put_char_trace_character videoPost]
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
    rfl
  have videoNotCr : readByteReg (iretData video.exited) .al≠BitVec.ofNat 8 13 := by rw [echoed]; exact notCr
  obtain ⟨remaining,returnEqual,tail,returnCode,returnPost⟩ :=
    put_char_until_return videoCode videoPost.entry stop videoNotCr videoTail
  have full := get_token_echo_single_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate notCr
    video.valid video.firmware video.returned video.service video.abi
  exact ⟨video,remaining,tailEvents,by omega,eventList,tail,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_echo_single
