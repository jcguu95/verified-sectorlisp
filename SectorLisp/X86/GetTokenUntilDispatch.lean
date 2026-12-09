import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.GetTokenTraceDispatch
import SectorLisp.X86.GetTokenLoopDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A first-stop tail ending at118 has positive count at any distinct
interpreter IP. This is obtained from its exact raw erasure. -/
theorem token_until_before_stop {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {offset : Word}
    (known : st.ip=offset) (apart : offset≠118) (finish : out.ip=118)
    (run : BiosExecutionUntil halt count st out world after events) : count≠0 :=
  token_trace_before_stop known apart finish (bios_until_raw run)

/-- The actual first-stop88/90/92 prefix must execute its three CPU instructions.
Their deterministic state is extracted from the observed run, leaving its
full remaining first-stop BIOS/CPU trace at the actual store-or-skip branch entry. -/
theorem get_token_until_dispatch {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=88) (finish : out.ip=118)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=3+remaining ∧ BiosExecutionUntil halt remaining (getTokenLoopSkip before) out world after events ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧ GetTokenLoopDispatchPost before (getTokenLoopSkip before) := by
  have lookIp : (getTokenLoopLook before).ip=90 := by change before.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by change (getTokenLoopLook before).ip+2=92; rw [lookIp]; rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := get_token_until_cpu_head code .look entry
    (token_until_before_stop entry (by decide) finish run) run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .look) 2 before=getTokenLoopLook before := rfl
  simp only [getTokenSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,secondCount,secondEqual,secondTail⟩ := get_token_until_cpu_head lookCode .space lookIp
    (token_until_before_stop lookIp (by decide) finish firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .space) 2 (getTokenLoopLook before)=getTokenLoopSpace before := rfl
  simp only [getTokenSiteLength] at secondTail
  rw [secondFixed] at secondTail
  obtain ⟨thirdAux,remaining,thirdEqual,tail⟩ := get_token_until_cpu_head compareCode .skip compareIp
    (token_until_before_stop compareIp (by decide) finish secondTail) secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .skip) 2 (getTokenLoopSpace before)=getTokenLoopSkip before := rfl
  simp only [getTokenSiteLength] at tail
  rw [thirdFixed] at tail
  have dispatch := get_token_loop_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.token_until_before_stop
#print axioms SectorLisp.X86.get_token_until_dispatch
