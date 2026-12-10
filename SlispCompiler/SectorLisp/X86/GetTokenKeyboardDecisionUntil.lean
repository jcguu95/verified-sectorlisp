import SectorLisp.X86.GetTokenKeyboardEchoUntil
import SectorLisp.X86.GetTokenDecisionUntil
import SectorLisp.X86.GetTokenKeyboardDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract the actual first-stop98 keyboard/echo/decision segment. The old pending
DL determines the decision budget, and the processed normalized key decides
its88/118 target. The same original firmware data yields the full post;
all remaining first-stop execution and BIOS events are left intact. -/
theorem get_token_until_keyboard_decision {semantic : AssemblyLisp.EvalState} {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=98) (stop : out.ip=118)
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
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness st world)
      (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg st .dl)+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionUntil halt remaining (tokenDecisionState echo.out) out echo.after after tailEvents ∧
      GetTokenKeyboardDecisionPost semantic st (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish := by
  obtain ⟨keyboard,echo,decisionCount,tailEvents,echoEqual,eventEqual,decisionTail,echoPost⟩ :=
    get_token_until_keyboard_echo rep prefixRep scanRep high code entry stop cs ss lower upper fields tableSeparate
      keyboardAssumption firstAssumption secondAssumption run
  obtain ⟨remaining,decisionEqual,tail,decisionCode,decisionPost⟩ :=
    get_token_until_decision echoPost.code echoPost.entry stop decisionTail
  have countSame : tokenDecisionCount (readByteReg echo.out .al)=tokenDecisionCount (readByteReg st .dl) :=
    congrArg tokenDecisionCount echoPost.oldCharacter
  have full := get_token_keyboard_decision_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  rw [countSame] at decisionEqual
  exact ⟨keyboard,echo,remaining,tailEvents,by omega,eventEqual,tail,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_keyboard_decision
