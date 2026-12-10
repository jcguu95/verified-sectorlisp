import SectorLisp.X86.GetTokenCallerPrefix
import SectorLisp.X86.GetTokenKeyboardRepresentation

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual keyboard-return resources before echo. The real key/queue and
BIOS frame are retained alongside complete Lisp/token/table/code resources.
This contract is derived from the actual finite firmware witness. -/
structure GetTokenCallerKeyboardPost (semantic : AssemblyLisp.EvalState)
    (original before out : State) (key : BiosKey) (world after : BiosWorld)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  keyboard : GetTokenKeyboardPost before out key world after
  representation : EvalMemoryRep semantic out
  «prefix» : TokenPrefixRep out scratch token
  symbols : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  stack : out.regs .sp=original.regs .sp-2
  active : ¬getObjectScanOrCaller original out

/-- Invert the real INT98 in an arbitrary first118-or-caller trace. Its
actual firmware path supplies finite termination; the independent keyboard
ABI is applied to that same path. SPorig−2 and IP98 derive nonemptiness
without any successful scanner endpoint. The actual returned100 frame
retains the original caller depth and SAME remaining BIOS/CPU tail. -/
theorem get_token_caller_until_keyboard {semantic : AssemblyLisp.EvalState}
    {original before out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded before) (entry : before.ip=98)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (stack : before.regs .sp=original.regs .sp-2)
    (assumption : KeyboardFirmwareAssumption before world)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ (keyboard : KeyboardFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=keyboard.firmwareCount+2+remaining ∧ events=.keyboard keyboard.key::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (keyboard.firmwareCount+2)
        before (iretData keyboard.exited) world keyboard.after [.keyboard keyboard.key] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining
        (iretData keyboard.exited) out keyboard.after after tailEvents ∧
      GetTokenCallerKeyboardPost semantic original before (iretData keyboard.exited)
        keyboard.key world keyboard.after scratch token records finish := by
  have active : ¬getObjectScanOrCaller original before := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (98 : Word)≠118) (entry.symm.trans ip)
    · exact intern_caller_saved_stack_active stack caller
  have nonempty : count≠0 := by
    intro zero
    subst count
    have stopped := bios_until_stopped run
    have steps := bios_until_steps run
    cases steps
    exact active stopped
  obtain ⟨keyboard,remaining,tailEvents,cost,eventOrder,tail⟩ :=
    get_token_until_keyboard_witness code entry nonempty assumption run
  have layout : InterruptLayout before := ⟨ss,by omega,upper⟩
  have actual := keyboard_firmware_witness_execution keyboard layout code entry
  have post := actual.2.2
  have represented := get_token_keyboard_eval_memory rep layout post
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keptPrefix := get_token_keyboard_prefix prefixRep layout post rep.heap.ds high
  have symbols := get_token_keyboard_symbol_scan scanRep layout post rep.heap.ds (by omega)
  have loaded := get_token_keyboard_code layout post code cs
  have afterStack : (iretData keyboard.exited).regs .sp=original.regs .sp-2 := post.stack.trans stack
  have afterActive : ¬getObjectScanOrCaller original (iretData keyboard.exited) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (100 : Word)≠118) (post.entry.symm.trans ip)
    · exact intern_caller_saved_stack_active afterStack caller
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  have call : BiosMachineCall (keyboard.firmwareCount+2) before (iretData keyboard.exited)
      world keyboard.after (.keyboard keyboard.key) :=
    .run decoded keyboard.valid keyboard.firmware keyboard.returned keyboard.service rfl
  exact ⟨keyboard,remaining,tailEvents,cost,eventOrder,bios_prefix_service_one active call,tail,
    ⟨post,represented,keptPrefix,symbols,loaded,afterStack,afterActive⟩⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_keyboard
