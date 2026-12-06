import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.GetTokenEchoUntil
import SectorLisp.X86.GetTokenKeyboardEcho

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- First-stop98 execution determines its actual keyboard and echo firmware.
The same extracted witnesses give the processed key/cache/normalized byte
and full resource frame. The ABI assumptions contain no interpreter output;
finite handler execution is supplied by the observed first-stop trace itself. -/
theorem get_token_until_keyboard_echo {semantic : AssemblyLisp.EvalState} {halt : State → Prop} {count : Nat} {st out : State}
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
      count=keyboard.firmwareCount+2+echo.count+remaining ∧
      events=(.keyboard keyboard.key::echo.events)++tailEvents ∧
      BiosExecutionUntil halt remaining echo.out out echo.after after tailEvents ∧
      GetTokenKeyboardEchoPost semantic st echo.out keyboard.key world echo.after scratch token records finish := by
  obtain ⟨keyboard,echoCount,echoEvents,keyEqual,keyEvents,keyTail⟩ :=
    get_token_until_keyboard_witness code entry (token_until_before_stop entry (by decide) stop run) keyboardAssumption run
  have layout : InterruptLayout st := ⟨ss,by omega,upper⟩
  have keyRun := keyboard_firmware_witness_execution keyboard layout code entry
  have keyPost := keyRun.2.2
  have keyRep := get_token_keyboard_eval_memory rep layout keyPost
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keyPrefix := get_token_keyboard_prefix prefixRep layout keyPost rep.heap.ds high
  have keyScan := get_token_keyboard_symbol_scan scanRep layout keyPost rep.heap.ds (by omega)
  have keyCode := get_token_keyboard_code layout keyPost code cs
  obtain ⟨echo,remaining,tailEvents,echoEqual,eventEqual,tail,echoPost⟩ :=
    get_token_until_echo keyRep keyPrefix keyScan high keyCode keyPost.entry stop
      ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
      (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper)
      (by intro symbol car cdr defined; rw [keyPost.stack]; exact fields symbol car cdr defined)
      (by rw [keyPost.stack]; exact tableSeparate)
      (firstAssumption keyboard) (secondAssumption keyboard) keyTail
  have full := get_token_keyboard_echo_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  refine ⟨keyboard,echo,remaining,tailEvents,by omega,?_,tail,full.2.2⟩
  rw [keyEvents,eventEqual]
  simp only [List.cons_append]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_keyboard_echo
