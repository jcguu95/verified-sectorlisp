import SectorLisp.X86.GetTokenLoopPrefix
import SectorLisp.X86.GetTokenKeyboardDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure GetTokenIterationPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (key : BiosKey) (world after : BiosWorld) (scratch : Nat) (token : List Byte)
    (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)
  representation : EvalMemoryRep (keyboardEchoState semantic key) out
  «prefix» : TokenPrefixRep out scratch (appendTokenByte (readByteReg before .dl) token)
  symbols : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  queue : world.keys=key::after.keys
  cache : out.regs .bp=key.word
  stack : out.regs .sp=before.regs .sp
  destination : out.regs .di=BitVec.ofNat 16 (scratch+(appendTokenByte (readByteReg before .dl) token).length)
  savedCharacter : out.regs .si=if (readByteReg before .dl).toNat≤32 then before.regs .si else (getTokenLoopLook before).regs .ax
  oldCharacter : readByteReg out .al=readByteReg before .dl
  newCharacter : readByteReg out .dl=normalizeEchoByte key.ascii
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg

/-- A complete actual88 iteration: append pending DL, INT16 read, true
cache/CALL/teletype echo (including CR→LF), then the real105 branch to88 or118.
Only finite firmware paths and independent BIOS ABI are supplied. Token,
queue, cache, scratch cursor and saved last character are computed outputs. -/
theorem get_token_iteration_execution {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (auxiliary : Bool)
    (keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after)
    (rep : EvalMemoryRep semantic before) (prefixRep : TokenPrefixRep before scratch token)
    (scan : SymbolScanRep before 0 records finish) (scratchHigh : 32768≤scratch)
    (destination : before.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536)
    (heapSeparate : 32768+4*semantic.data.next≤(before.regs .di).toNat)
    (code : RuntimeCodeLoaded before) (entry : before.ip=88) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    ArchitectureCore.Steps
      (tokenLoopPrefixCount (readByteReg before .dl)+(keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl)))
      before (tokenDecisionState echo.out) ∧
    BiosExecution
      (tokenLoopPrefixCount (readByteReg before .dl)+(keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl)))
      before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
    GetTokenIterationPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish := by
  have prefixRun := get_token_loop_prefix_execution rep prefixRep scan destination room heapSeparate code entry forward cs es ss auxiliary world
  have prefixPost := prefixRun.2.2.2
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs : (tokenLoopPrefixState auxiliary before).segments .cs=0x7c0 := (congrFun prefixPost.segments .cs).trans cs
  have middleSs : (tokenLoopPrefixState auxiliary before).segments .ss=0x7c0 := (congrFun prefixPost.segments .ss).trans ss
  have decision := get_token_keyboard_decision_execution keyboard echo prefixPost.represented prefixPost.prefix prefixPost.symbols
    scratchHigh prefixRun.2.2.1 prefixPost.entry middleCs middleSs
    (by rw [middleSp]; exact lower) (by rw [middleSp]; exact upper)
    (by intro symbol car cdr defined; rw [middleSp]; exact fields symbol car cdr defined)
    (by rw [middleSp]; exact tableSeparate)
  have keyPost := decision.2.2
  have middleCount : tokenDecisionCount (readByteReg (tokenLoopPrefixState auxiliary before) .dl)=tokenDecisionCount (readByteReg before .dl) :=
    congrArg tokenDecisionCount prefixPost.pending
  have keyBios : BiosExecution (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
      (tokenLoopPrefixState auxiliary before) (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    rw [← middleCount]
    exact decision.2.1
  have run : BiosExecution
      (tokenLoopPrefixCount (readByteReg before .dl)+(keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl)))
      before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    simpa only [List.nil_append] using bios_execution_append prefixRun.2.1 keyBios
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (tokenDecisionState echo.out) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have middleAbove : ((tokenLoopPrefixState auxiliary before).regs .sp).toNat≤offset.toNat := by rw [middleSp]; exact above
    exact (keyPost.callerWords offset middleAbove bound).trans (prefixPost.caller offset bound)
  have post : GetTokenIterationPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish :=
    ⟨by rw [keyPost.entry,prefixPost.pending],keyPost.representation,keyPost.prefixRep,keyPost.scanRep,keyPost.code,keyPost.queue,
      keyPost.cache,keyPost.stack.trans middleSp,
      (keyPost.registers .di (by decide) (by decide) (by decide) (by decide)).trans prefixPost.destination,
      (keyPost.registers .si (by decide) (by decide) (by decide) (by decide)).trans prefixPost.savedCharacter,
      keyPost.oldCharacter.trans prefixPost.pending,keyPost.newCharacter,keyPost.segments.trans prefixPost.segments,
      keyPost.direction.trans prefixPost.direction,keyPost.interrupt.trans prefixPost.interrupt,keyPost.trap.trans prefixPost.trap,caller,
      by intro reg notAx notDx notSp notBp notSi notDi;
         exact (keyPost.registers reg notAx notDx notSp notBp).trans (prefixPost.registers reg notAx notSi notDi)⟩
  exact ⟨bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_iteration_execution
