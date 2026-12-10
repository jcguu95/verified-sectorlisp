import SectorLisp.X86.GetTokenUntilDispatch
import SectorLisp.X86.GetTokenEchoPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Extract actual100 MOV BP,AX /102 CALL PutChar149 from a first-stop trace.
The real CALL creates return word105 and its heap/code/stack frame; no
successful echo or caller address is supplied. The remaining trace starts
at that actual called state, retaining its original world/events. -/
theorem get_token_until_echo_prelude {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {heap : Heap} {next : Nat} (rep : MachineHeap st heap next)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (finish : out.ip=118)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=2+remaining ∧ BiosExecutionUntil halt remaining (getTokenEchoCall st) out world after events ∧
      MachineHeap (getTokenEchoCall st) heap next ∧ RuntimeCodeLoaded (getTokenEchoCall st) ∧
      (getTokenEchoCall st).ip=149 ∧ loadWord (getTokenEchoCall st) .ss ((getTokenEchoCall st).regs .sp)=105 := by
  have cacheCode : RuntimeCodeLoaded (getTokenCache st) := code
  have cacheIp : (getTokenCache st).ip=102 := by change st.ip+2=102; rw [entry]; rfl
  obtain ⟨cacheAux,cacheCount,cacheEqual,cacheTail⟩ := get_token_until_cpu_head code .cache entry
    (token_until_before_stop entry (by decide) finish run) run
  have cacheFixed : RuntimeCore.execute cacheAux (getTokenSiteInstruction .cache) 2 st=getTokenCache st := rfl
  simp only [getTokenSiteLength] at cacheTail
  rw [cacheFixed] at cacheTail
  obtain ⟨callAux,remaining,callEqual,tail⟩ := get_token_until_cpu_head cacheCode .echo cacheIp
    (token_until_before_stop cacheIp (by decide) finish cacheTail) cacheTail
  have callFixed : RuntimeCore.execute callAux (getTokenSiteInstruction .echo) 3 (getTokenCache st)=getTokenEchoCall st := rfl
  simp only [getTokenSiteLength] at tail
  rw [callFixed] at tail
  have entered := get_token_echo_prelude_execution rep code entry cs ss lower upper world
  exact ⟨remaining,by omega,tail,entered.2.2.1,entered.2.2.2.1,entered.2.2.2.2.1,get_token_echo_return_word entry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_echo_prelude
