import SectorLisp.X86.GetTokenCallerKeyboard
import SectorLisp.X86.GetTokenCallerEcho
import SectorLisp.X86.GetTokenKeyboardEcho

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Actual keyboard98 plus single-or-CR echo before READ caller return.
The SAME original finite firmware witnesses derive processed key, normalized
DL, cache, queue and complete Lisp/token/table/caller frames at105. Exact
count/event partitions and the guarded prefix preserve the original tail.
Only initial resources and independent ABIs are assumed; no successful
endpoint118, supplied token result or replacement firmware run is used. -/
theorem get_token_caller_until_keyboard_echo {semantic : AssemblyLisp.EvalState} {count : Nat} {original st out : State}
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
      count=keyboard.firmwareCount+2+echo.count+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (keyboard.firmwareCount+2+echo.count)
        st echo.out world echo.after (.keyboard keyboard.key::echo.events) ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining echo.out out echo.after after tailEvents ∧
      GetTokenKeyboardEchoPost semantic st echo.out keyboard.key world echo.after scratch token records finish ∧
      echo.out.regs .sp=original.regs .sp-2 ∧ ¬getObjectScanOrCaller original echo.out := by
  obtain ⟨keyboard,echoCount,echoEvents,keyEqual,keyEvents,keyPrefixRun,keyTail,keyResources⟩ :=
    get_token_caller_until_keyboard rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
      stack keyboardAssumption run
  have keyPost := keyResources.keyboard
  have keyRep := keyResources.representation
  have keyPrefix := keyResources.prefix
  have keyScan := keyResources.symbols
  have keyCode := keyResources.code
  obtain ⟨echo,remaining,tailEvents,echoEqual,eventEqual,echoPrefixRun,tail,echoPost,afterStack,afterActive⟩ :=
    get_token_caller_until_echo keyRep keyPrefix keyScan high keyCode keyPost.entry keyResources.stack
      ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
      (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper)
      (by intro symbol car cdr defined; rw [keyPost.stack]; exact fields symbol car cdr defined)
      (by rw [keyPost.stack]; exact tableSeparate)
      (firstAssumption keyboard) (secondAssumption keyboard) keyTail
  have full := get_token_keyboard_echo_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (keyboard.firmwareCount+2+echo.count)
      st echo.out world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.cons_append,List.nil_append] using bios_prefix_append keyPrefixRun echoPrefixRun
  refine ⟨keyboard,echo,remaining,tailEvents,by omega,?_,prefixRun,tail,full.2.2,afterStack,afterActive⟩
  rw [keyEvents,eventEqual]
  simp only [List.cons_append]

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_keyboard_echo
