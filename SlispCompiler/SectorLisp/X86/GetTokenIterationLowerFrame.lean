import SectorLisp.X86.GetTokenLoopLowerFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Compose the actual keyboard/echo/decision on the same firmware witnesses.
Independent ABI protects arbitrary low bytes, including future append slots. -/
theorem get_token_keyboard_decision_lower_frame {semantic : AssemblyLisp.EvalState}
    {before : State} {world : BiosWorld} {scratch finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)}
    (keyboard : KeyboardFirmwareWitness before world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    {point : Address} (protection : TokenLowerProtected before point) :
    (tokenDecisionState echo.out).memory point=before.memory point := by
  have layout : InterruptLayout before := ⟨ss,by omega,upper⟩
  have keyRun := keyboard_firmware_witness_execution keyboard layout code entry
  have keyPost := keyRun.2.2
  have keyRep := get_token_keyboard_eval_memory rep layout keyPost
    (by intro symbol car cdr defined; have below := fields symbol car cdr defined; omega)
  have keyCode := get_token_keyboard_code layout keyPost code cs
  have protectedKey : TokenLowerProtected (iretData keyboard.exited) point := by
    unfold TokenLowerProtected
    rw [keyPost.stack]
    exact protection
  have echoByte := get_token_echo_lower_frame echo keyRep.heap keyCode keyPost.entry
    ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
    (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper) protectedKey
  have keyEcho := get_token_keyboard_echo_execution keyboard echo rep prefixRep scan high code entry cs ss
    lower upper fields tableSeparate
  have decision := get_token_decision_execution keyEcho.2.2.code keyEcho.2.2.entry echo.after
  rw [decision.2.2.2.1.memory]
  exact echoByte.trans (get_token_keyboard_lower_frame keyPost protection)

/-- The actual88 iteration preserves low bytes through prefix, real BIOS
services and branch. The frame uses the same AF/key/echo witnesses that the
observed-run inversion provides; nothing promises the resulting memory. -/
theorem get_token_iteration_lower_frame {semantic : AssemblyLisp.EvalState}
    {before : State} {world : BiosWorld} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool)
    (keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after)
    {point : Address} (protection : TokenLowerProtected before point) :
    (tokenDecisionState echo.out).memory point=before.memory point := by
  have prefixRun := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols
    ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward
    ready.cs ready.es ready.ss auxiliary world
  have post := prefixRun.2.2.2
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    post.registers .sp (by decide) (by decide) (by decide)
  have protectedMiddle : TokenLowerProtected (tokenLoopPrefixState auxiliary before) point := by
    unfold TokenLowerProtected
    rw [middleSp]
    exact protection
  have tail := get_token_keyboard_decision_lower_frame keyboard echo post.represented post.prefix post.symbols
    ready.scratchHigh prefixRun.2.2.1 post.entry
    ((congrFun post.segments .cs).trans ready.cs) ((congrFun post.segments .ss).trans ready.ss)
    (by rw [middleSp]; exact ready.lower) (by rw [middleSp]; exact ready.upper)
    (by intro symbol car cdr defined; rw [middleSp]; exact ready.atomicSeparate symbol car cdr defined)
    (by rw [middleSp]; exact ready.tableSeparate) protectedMiddle
  exact tail.trans (get_token_loop_lower_frame ready entry auxiliary world protection)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_keyboard_decision_lower_frame
#print axioms SectorLisp.X86.get_token_iteration_lower_frame
