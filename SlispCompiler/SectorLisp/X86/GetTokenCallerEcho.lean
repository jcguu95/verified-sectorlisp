import SectorLisp.X86.GetTokenCallerEchoSingle
import SectorLisp.X86.GetTokenCallerEchoCr
import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Unified actual single-or-CR echo inverse before a READ caller marker.
The source byte selects only the proof case; every firmware body, AF, count,
world and event comes from the original trace. Both paths yield the same
full represented echo contract and original caller depth at105, without an
endpoint118 premise or supplied successful echo witness. -/
theorem get_token_caller_until_echo {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (secondAssumption : readByteReg st .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (witness : GetTokenEchoFirmwareWitness st world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.count+remaining ∧ events=witness.events++tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) witness.count st witness.out world witness.after witness.events ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining witness.out out witness.after after tailEvents ∧
      GetTokenEchoPost semantic st witness.out scratch token records finish ∧ witness.out.regs .sp=original.regs .sp-2 ∧
      ¬getObjectScanOrCaller original witness.out := by
  by_cases cr : readByteReg st .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,countEqual,eventEqual,prefixRun,tail,post,afterStack,afterActive⟩ :=
      get_token_caller_until_echo_cr rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate cr
        firstAssumption (secondAssumption cr) run
    refine ⟨.cr cr first auxiliary second,remaining,tailEvents,countEqual,?_,prefixRun,tail,get_token_echo_cr_post cr post,afterStack,afterActive⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual
  · obtain ⟨video,remaining,tailEvents,countEqual,eventEqual,prefixRun,tail,post,afterStack,afterActive⟩ :=
      get_token_caller_until_echo_single rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate cr
        firstAssumption run
    refine ⟨.single cr video,remaining,tailEvents,countEqual,?_,prefixRun,tail,get_token_echo_single_post cr post,afterStack,afterActive⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_echo
