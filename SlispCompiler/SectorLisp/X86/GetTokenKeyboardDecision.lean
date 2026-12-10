import SectorLisp.X86.GetTokenKeyboardEcho
import SectorLisp.X86.GetTokenDecisionFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure GetTokenKeyboardDecisionPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (key : BiosKey) (world after : BiosWorld) (scratch : Nat) (token : List Byte)
    (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)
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

/-- Complete98 keyboard/echo/decision reaches88 or118 according to old DL
and the actual normalized processed key. The decision count is derived from
old DL before execution. Only real firmware witnesses/independent ABI are
supplied; all interpreter instructions, memory frames and outputs are derived. -/
theorem get_token_keyboard_decision_execution {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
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
    ArchitectureCore.Steps (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
      before (tokenDecisionState echo.out) ∧
      BiosExecution (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
        before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
      GetTokenKeyboardDecisionPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish := by
  have keyEcho := get_token_keyboard_echo_execution keyboard echo rep prefixRep scanRep high code entry cs ss lower upper fields tableSeparate
  have keyPost := keyEcho.2.2
  have decision := get_token_decision_execution keyPost.code keyPost.entry echo.after
  have decisionPost := decision.2.2.2.1
  have countSame : tokenDecisionCount (readByteReg echo.out .al)=tokenDecisionCount (readByteReg before .dl) :=
    congrArg tokenDecisionCount keyPost.oldCharacter
  have decisionBios : BiosExecution (tokenDecisionCount (readByteReg before .dl)) echo.out (tokenDecisionState echo.out) echo.after echo.after [] := by
    rw [← countSame]
    exact decision.2.1
  have run : BiosExecution (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
      before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.append_nil] using bios_execution_append keyEcho.2.1 decisionBios
  have target : (tokenDecisionState echo.out).ip=tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte keyboard.key.ascii) := by
    rw [decisionPost.entry,keyPost.oldCharacter,keyPost.newCharacter]
  have oldCharacter : readByteReg (tokenDecisionState echo.out) .al=readByteReg before .dl := by
    unfold readByteReg
    rw [decisionPost.registers]
    exact keyPost.oldCharacter
  have newCharacter : readByteReg (tokenDecisionState echo.out) .dl=normalizeEchoByte keyboard.key.ascii := by
    unfold readByteReg
    rw [decisionPost.registers]
    exact keyPost.newCharacter
  have callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (tokenDecisionState echo.out) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    exact (get_token_decision_stack_word decisionPost offset).trans (keyPost.callerWords offset above bound)
  have post : GetTokenKeyboardDecisionPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish :=
    ⟨target,get_token_decision_eval_memory keyPost.representation decisionPost,
      get_token_decision_prefix keyPost.prefixRep decisionPost,get_token_decision_symbol_scan keyPost.scanRep decisionPost,
      decision.2.2.1,keyPost.queue,(congrFun decisionPost.registers .bp).trans keyPost.cache,
      (congrFun decisionPost.registers .sp).trans keyPost.stack,oldCharacter,newCharacter,
      decisionPost.segments.trans keyPost.segments,
      (fun reg notAx notDx notSp notBp => (congrFun decisionPost.registers reg).trans (keyPost.registers reg notAx notDx notSp notBp)),
      decisionPost.direction.trans keyPost.direction,decisionPost.interrupt.trans keyPost.interrupt,
      decisionPost.trap.trans keyPost.trap,callerWords⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_keyboard_decision_execution
