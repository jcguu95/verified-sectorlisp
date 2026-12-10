import SectorLisp.X86.GetObjectCallerPrelude
import SectorLisp.X86.GetTokenLoopDispatch

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem marker_active {original st : State} {offset : Word}
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2) :
    ¬getObjectScanOrCaller original st := by
  intro hit
  rcases hit with ip | caller
  · exact apart (entry.symm.trans ip)
  · exact intern_caller_saved_stack_active stack caller

private theorem marker_count {original st out : State} {offset : Word} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact marker_active entry apart stack stopped

/-- The actual88/90/92 CPU dispatch must execute before either118 or the
original READ caller can halt. Actual SPorig−2 and each decoded IP establish
nonemptiness locally; a successful scanner endpoint is never assumed.
The same remaining trace and read-only status/register frame are retained. -/
theorem get_token_caller_until_dispatch {original before out : State} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=88)
    (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 3 before (getTokenLoopSkip before) world world [] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (getTokenLoopSkip before) out world after events ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧ GetTokenLoopDispatchPost before (getTokenLoopSkip before) := by
  have lookIp : (getTokenLoopLook before).ip=90 := by change before.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by change (getTokenLoopLook before).ip+2=92; rw [lookIp]; rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  have lookStack : (getTokenLoopLook before).regs .sp=original.regs .sp-2 := stack
  have compareStack : (getTokenLoopSpace before).regs .sp=original.regs .sp-2 := stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := get_token_until_cpu_head code .look entry
    (marker_count entry (by decide) stack run) run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .look) 2 before=getTokenLoopLook before := rfl
  simp only [getTokenSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,secondCount,secondEqual,secondTail⟩ := get_token_until_cpu_head lookCode .space lookIp
    (marker_count lookIp (by decide) lookStack firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .space) 2 (getTokenLoopLook before)=getTokenLoopSpace before := rfl
  simp only [getTokenSiteLength] at secondTail
  rw [secondFixed] at secondTail
  obtain ⟨thirdAux,remaining,thirdEqual,tail⟩ := get_token_until_cpu_head compareCode .skip compareIp
    (marker_count compareIp (by decide) compareStack secondTail) secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .skip) 2 (getTokenLoopSpace before)=getTokenLoopSkip before := rfl
  simp only [getTokenSiteLength] at tail
  rw [thirdFixed] at tail
  have dispatch := get_token_loop_dispatch_execution code entry world
  have firstStep : RuntimeCore.Step before (getTokenLoopLook before) :=
    ⟨false,get_token_site_step code .look entry false⟩
  have secondStep : RuntimeCore.Step (getTokenLoopLook before) (getTokenLoopSpace before) :=
    ⟨false,get_token_site_step lookCode .space lookIp false⟩
  have thirdStep : RuntimeCore.Step (getTokenLoopSpace before) (getTokenLoopSkip before) :=
    ⟨false,get_token_site_step compareCode .skip compareIp false⟩
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) 3 before
      (getTokenLoopSkip before) world world [] :=
    .cpu (marker_active entry (by decide) stack) firstStep
      (.cpu (marker_active lookIp (by decide) lookStack) secondStep
        (.cpu (marker_active compareIp (by decide) compareStack) thirdStep (.zero _ _)))
  exact ⟨remaining,by omega,prefixRun,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_dispatch
