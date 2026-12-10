import SectorLisp.X86.GetTokenUntilDispatch
import SectorLisp.X86.GetTokenEntryPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Invert the actual initial86 MOV DI,CX while retaining the same
first-stop interpreter tail. The instruction runs once and creates the true
scratch frontier; no preinitialized loop or input/output result is supplied. -/
theorem get_token_until_enter {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=86) (stop : out.ip=118)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=1+remaining ∧
      BiosExecutionUntil halt remaining (getTokenEnter before) out world after events ∧
      RuntimeCodeLoaded (getTokenEnter before) ∧ GetTokenEnterPost before (getTokenEnter before) := by
  obtain ⟨auxiliary,remaining,countEqual,tail⟩ := get_token_until_cpu_head code .enter entry
    (token_until_before_stop entry (by decide) stop run) run
  have fixed : RuntimeCore.execute auxiliary (getTokenSiteInstruction .enter) 2 before=getTokenEnter before := rfl
  simp only [getTokenSiteLength] at tail
  rw [fixed] at tail
  have entered := get_token_enter_execution code entry world
  exact ⟨remaining,by omega,tail,entered.2.2.1,entered.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_enter
