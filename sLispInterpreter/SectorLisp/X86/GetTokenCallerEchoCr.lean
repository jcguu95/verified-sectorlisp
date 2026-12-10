import SectorLisp.X86.PutCharCallerCr
import SectorLisp.X86.GetTokenCallerEchoPrelude
import SectorLisp.X86.GetTokenEchoCr

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Full actual CR echo100→105 before READ caller return. The original two
finite video handlers and XOR AF yield CR/LF requests, complete Lisp heap,
cache/token/table/caller frames and a guarded prefix with SAME remaining
execution. Returned SPorig−2 and IP105 exclude early READ return; there is
no successful endpoint118 or supplied echo-state premise. -/
theorem get_token_caller_until_echo_cr {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (secondAssumption : ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=first.firmwareCount+second.firmwareCount+15+remaining ∧
      events=.teletype first.request::.teletype second.request::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (first.firmwareCount+second.firmwareCount+15)
        st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharReturn (iretData second.exited)) out second.after after tailEvents ∧
      GetTokenEchoCrPost semantic st (putCharReturn (iretData second.exited)) scratch token records finish ∧
      (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-2 ∧
      ¬getObjectScanOrCaller original (putCharReturn (iretData second.exited)) := by
  obtain ⟨echoCount,echoEqual,echoPrefix,echoTail,echoRep,echoToken,echoSymbols,echoCode,echoIp,echoStack,echoWord⟩ :=
    get_token_caller_until_echo_prelude rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate stack run
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) :=
    ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,
      by rw [echoRegs.1,decrement]; omega,by rw [echoRegs.1,decrement]; omega⟩
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  have echoCr : readByteReg (getTokenEchoCall st) .al=BitVec.ofNat 8 13 := by
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoRegs.2.2.1 .ax (by decide) (by decide)]
    exact cr
  obtain ⟨first,auxiliary,second,remaining,tailEvents,crEqual,eventList,crPrefix,tail,crPost,crStack,crActive⟩ :=
    put_char_caller_until_cr (depth := 4) echoCode echoIp (by decide) (by decide) echoStack
      layout echoCs echoCr firstAssumption secondAssumption echoTail
  have full := get_token_echo_cr_execution rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate cr
    first.valid first.firmware first.returned first.service first.abi auxiliary
    second.valid second.firmware second.returned second.service second.abi
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (first.firmwareCount+second.firmwareCount+15)
      st (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using bios_prefix_append echoPrefix crPrefix
  have afterStack : (putCharReturn (iretData second.exited)).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  have afterActive := get_object_internal_marker_active (depth := 2) full.2.2.entry (by decide) (by decide) afterStack
  exact ⟨first,auxiliary,second,remaining,tailEvents,by omega,eventList,prefixRun,tail,full.2.2,afterStack,afterActive⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_echo_cr
