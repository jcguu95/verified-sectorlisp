import SectorLisp.X86.GetTokenEchoPrefix
import SectorLisp.X86.GetTokenDecisionPrefix
import SectorLisp.X86.GetTokenKeyboardDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Actual98 keyboard plus single/CR echo is a guarded prefix. Same finite
firmware data derives complete key/cache/token/caller output conditions. -/
theorem get_token_keyboard_echo_prefix {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (keyboard : KeyboardFirmwareWitness before world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    BiosExecutionPrefix (fun state => state.ip=118) (keyboard.firmwareCount+2+echo.count)
      before echo.out world echo.after (.keyboard keyboard.key::echo.events) ∧
      GetTokenKeyboardEchoPost semantic before echo.out keyboard.key world echo.after scratch token records finish := by
  have layout : InterruptLayout before := ⟨ss,by omega,upper⟩
  have keyRun := keyboard_firmware_witness_execution keyboard layout code entry
  have keyPost := keyRun.2.2
  have keyRep := get_token_keyboard_eval_memory rep layout keyPost
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keyPrefix := get_token_keyboard_prefix prefixRep layout keyPost rep.heap.ds high
  have keyScan := get_token_keyboard_symbol_scan scanRep layout keyPost rep.heap.ds (by omega)
  have keyCode := get_token_keyboard_code layout keyPost code cs
  have echoRun := get_token_echo_witness_prefix echo keyRep keyPrefix keyScan high keyCode keyPost.entry
    ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
    (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper)
    (by intro symbol car cdr defined; rw [keyPost.stack]; exact fields symbol car cdr defined)
    (by rw [keyPost.stack]; exact tableSeparate)
  have keyboardPrefix := keyboard_firmware_prefix keyboard code entry
  have full := get_token_keyboard_echo_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  exact ⟨by simpa only [List.cons_append,List.nil_append] using bios_prefix_append keyboardPrefix echoRun.1,full.2.2⟩

/-- Actual98 keyboard/echo plus105 decision stays before the first118
until its computed88/118 destination. The budget derives from original DL. -/
theorem get_token_keyboard_decision_prefix {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (keyboard : KeyboardFirmwareWitness before world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    BiosExecutionPrefix (fun state => state.ip=118)
      (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
      before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
      GetTokenKeyboardDecisionPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish := by
  have echoed := get_token_keyboard_echo_prefix keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  have post := echoed.2
  have decision := get_token_decision_guarded_prefix post.code post.entry echo.after
  have countSame : tokenDecisionCount (readByteReg echo.out .al)=tokenDecisionCount (readByteReg before .dl) :=
    congrArg tokenDecisionCount post.oldCharacter
  have decisionPrefix : BiosExecutionPrefix (fun state => state.ip=118) (tokenDecisionCount (readByteReg before .dl))
      echo.out (tokenDecisionState echo.out) echo.after echo.after [] := by
    rw [← countSame]
    exact decision.1
  have full := get_token_keyboard_decision_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  exact ⟨by simpa only [List.append_nil] using bios_prefix_append echoed.1 decisionPrefix,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_keyboard_echo_prefix
#print axioms SectorLisp.X86.get_token_keyboard_decision_prefix
