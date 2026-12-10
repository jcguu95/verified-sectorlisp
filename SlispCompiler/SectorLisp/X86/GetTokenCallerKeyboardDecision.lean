import SectorLisp.X86.GetTokenCallerKeyboardEcho
import SectorLisp.X86.GetTokenCallerDecision
import SectorLisp.X86.GetTokenKeyboardDecision

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Actual keyboard/echo/decision98→88-or118 before READ caller return.
Original processed key and pending DL determine the normalized byte/cache,
comparison budget and target. The same CPU/firmware witnesses yield the full
Lisp/token/table/caller post, guarded prefix and SAME remaining trace.
Internal SP is preserved; no successful endpoint118 premise is used. -/
theorem get_token_caller_until_keyboard_decision {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=98) (stack : st.regs .sp=original.regs .sp-2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8)
    (keyboardAssumption : KeyboardFirmwareAssumption st world)
    (firstAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
    (secondAssumption : ∀ (keyboard : KeyboardFirmwareWitness st world),
      readByteReg (iretData keyboard.exited) .al=BitVec.ofNat 8 13 →
      ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
        (auxiliary : Bool),
      TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness st world)
      (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl)+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original)
        (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl))
        st (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (tokenDecisionState echo.out) out echo.after after tailEvents ∧
      GetTokenKeyboardDecisionPost semantic st (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish ∧
      (tokenDecisionState echo.out).regs .sp=original.regs .sp-2 ∧
      ¬internCallerBoundary original (tokenDecisionState echo.out) := by
  obtain ⟨keyboard,echo,decisionCount,tailEvents,echoEqual,eventEqual,echoPrefix,decisionTail,echoPost,echoStack,echoActive⟩ :=
    get_token_caller_until_keyboard_echo rep prefixRep scanRep high code entry stack cs ss lower upper fields tableSeparate
      keyboardAssumption firstAssumption secondAssumption run
  obtain ⟨remaining,decisionEqual,decisionPrefix,tail,decisionCode,decisionPost⟩ :=
    get_token_caller_until_decision echoPost.code echoPost.entry echoStack decisionTail
  have countSame : tokenDecisionCount (readByteReg echo.out .al)=tokenDecisionCount (readByteReg st .dl) :=
    congrArg tokenDecisionCount echoPost.oldCharacter
  have full := get_token_keyboard_decision_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  rw [countSame] at decisionEqual decisionPrefix
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original)
      (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl))
      st (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.append_nil] using bios_prefix_append echoPrefix decisionPrefix
  have afterStack : (tokenDecisionState echo.out).regs .sp=original.regs .sp-2 := full.2.2.stack.trans stack
  exact ⟨keyboard,echo,remaining,tailEvents,by omega,eventEqual,prefixRun,tail,full.2.2,afterStack,
    get_object_internal_depth_active (depth := 2) (by decide) afterStack⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_keyboard_decision
