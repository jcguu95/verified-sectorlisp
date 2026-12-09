import SectorLisp.X86.GetTokenKeyboardRepresentation
import SectorLisp.X86.GetTokenEchoWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def keyboardEchoState (semantic : AssemblyLisp.EvalState) (key : BiosKey) : AssemblyLisp.EvalState :=
  {semantic with cache := key.word}

structure GetTokenKeyboardEchoPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (key : BiosKey) (world after : BiosWorld) (scratch : Nat) (token : List Byte)
    (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=105
  representation : EvalMemoryRep (keyboardEchoState semantic key) out
  prefixRep : TokenPrefixRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  queue : world.keys=key::after.keys
  cache : out.regs .bp=key.word
  stack : out.regs .sp=before.regs .sp
  oldCharacter : readByteReg out .al=readByteReg before .dl
  newCharacter : readByteReg out .dl=normalizeEchoByte key.ascii
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- Echo emits only teletype requests; both its real firmware observations
therefore retain the processed keyboard queue. -/
theorem get_token_echo_witness_queue {before : State} {world : BiosWorld}
    (witness : GetTokenEchoFirmwareWitness before world) : witness.after.keys=world.keys := by
  cases witness with
  | single notCr video => exact (bios_teletype_observation video.service).2.1
  | cr isCr first auxiliary second =>
    exact (bios_teletype_observation second.service).2.1.trans (bios_teletype_observation first.service).2.1

/-- Actual keyboard98, cache/CALL and complete single-or-CR echo reach105.
The processed key determines BP and normalized DL; the old DL becomes AL.
All finite firmware paths/ABI are explicit evidence. Full represented memory,
token/table/caller are derived without successful interpreter or Lisp outputs. -/
theorem get_token_keyboard_echo_execution {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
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
    ArchitectureCore.Steps (keyboard.firmwareCount+2+echo.count) before echo.out ∧
      BiosExecution (keyboard.firmwareCount+2+echo.count) before echo.out world echo.after (.keyboard keyboard.key::echo.events) ∧
      GetTokenKeyboardEchoPost semantic before echo.out keyboard.key world echo.after scratch token records finish := by
  have layout : InterruptLayout before := ⟨ss,by omega,upper⟩
  have keyRun := keyboard_firmware_witness_execution keyboard layout code entry
  have keyPost := keyRun.2.2
  have keyRep := get_token_keyboard_eval_memory rep layout keyPost
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keyPrefix := get_token_keyboard_prefix prefixRep layout keyPost rep.heap.ds high
  have keyScan := get_token_keyboard_symbol_scan scanRep layout keyPost rep.heap.ds (by omega)
  have keyCode := get_token_keyboard_code layout keyPost code cs
  have echoRun := get_token_echo_witness_execution echo keyRep keyPrefix keyScan high keyCode keyPost.entry
    ((congrFun keyPost.segments .cs).trans cs) ((congrFun keyPost.segments .ss).trans ss)
    (by rw [keyPost.stack]; exact lower) (by rw [keyPost.stack]; exact upper)
    (by intro symbol car cdr defined; rw [keyPost.stack]; exact fields symbol car cdr defined)
    (by rw [keyPost.stack]; exact tableSeparate)
  have echoPost := echoRun.2.2
  have stateCache : getTokenEchoState semantic (iretData keyboard.exited)=keyboardEchoState semantic keyboard.key := by
    unfold getTokenEchoState keyboardEchoState
    rw [keyPost.result]
  have fullRep : EvalMemoryRep (keyboardEchoState semantic keyboard.key) echo.out := by rw [← stateCache]; exact echoPost.representation
  have run : BiosExecution (keyboard.firmwareCount+2+echo.count) before echo.out world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.cons_append,List.nil_append] using bios_execution_append keyRun.2.1 echoRun.2.1
  have oldCharacter : readByteReg echo.out .al=readByteReg before .dl := by
    rw [echoPost.oldCharacter]
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [keyPost.registers .dx (by decide)]
  have newCharacter : readByteReg echo.out .dl=normalizeEchoByte keyboard.key.ascii := by
    rw [echoPost.newCharacter,get_token_keyboard_ascii keyPost]
  have callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord echo.out .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have actualAbove : ((iretData keyboard.exited).regs .sp).toNat≤offset.toNat := by rw [keyPost.stack]; exact above
    exact (echoPost.callerWords offset actualAbove bound).trans (get_token_keyboard_caller_word layout keyPost above bound)
  have post : GetTokenKeyboardEchoPost semantic before echo.out keyboard.key world echo.after scratch token records finish :=
    ⟨echoPost.entry,fullRep,echoPost.prefixRep,echoPost.scanRep,echoPost.code,
      by rw [get_token_echo_witness_queue echo]; exact keyPost.queue,
      echoPost.cache.trans keyPost.result,echoPost.stack.trans keyPost.stack,oldCharacter,newCharacter,
      echoPost.segments.trans keyPost.segments,
      (fun reg notAx notDx notSp notBp => (echoPost.registers reg notAx notDx notSp notBp).trans (keyPost.registers reg notAx)),
      echoPost.direction.trans keyPost.direction,echoPost.interrupt.trans keyPost.interrupt,echoPost.trap.trans keyPost.trap,callerWords⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_witness_queue
#print axioms SectorLisp.X86.get_token_keyboard_echo_execution
