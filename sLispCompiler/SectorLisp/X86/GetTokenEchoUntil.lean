import SectorLisp.X86.GetTokenEchoSingleUntil
import SectorLisp.X86.GetTokenEchoCrUntil
import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- A first-stop interpreter execution supplies its actual finite echo witness.
The source AL decides the single/CR path; firmware bodies and remaining first-stop
trace are extracted, rather than a successful echo being assumed. Both
paths retain the complete representation and caller frame. -/
theorem get_token_until_echo {semantic : AssemblyLisp.EvalState} {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (stop : out.ip=118)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (firstAssumption : TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall st)) world)
    (secondAssumption : readByteReg st .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall st)) world) (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (witness : GetTokenEchoFirmwareWitness st world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.count+remaining ∧ events=witness.events++tailEvents ∧
      BiosExecutionUntil halt remaining witness.out out witness.after after tailEvents ∧
      GetTokenEchoPost semantic st witness.out scratch token records finish := by
  by_cases cr : readByteReg st .al=BitVec.ofNat 8 13
  · obtain ⟨first,auxiliary,second,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_echo_cr rep prefixRep scanRep high code entry stop cs ss lower upper fields tableSeparate cr
        firstAssumption (secondAssumption cr) run
    refine ⟨.cr cr first auxiliary second,remaining,tailEvents,countEqual,?_,tail,get_token_echo_cr_post cr post⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual
  · obtain ⟨video,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_echo_single rep prefixRep scanRep high code entry stop cs ss lower upper fields tableSeparate cr
        firstAssumption run
    refine ⟨.single cr video,remaining,tailEvents,countEqual,?_,tail,get_token_echo_single_post cr post⟩
    simpa only [GetTokenEchoFirmwareWitness.events,List.cons_append,List.nil_append] using eventEqual

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_echo
