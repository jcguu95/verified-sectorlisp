import SectorLisp.X86.GetTokenKeyboardPrefix
import SectorLisp.X86.GetTokenLoopAppendPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Full actual88 append/keyboard/echo/decision is a guarded prefix.
Its true instructions and finite firmware witnesses supply the complete
iteration post; no successful interpreter or recursive token result is input. -/
theorem get_token_iteration_prefix {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance) (entry : before.ip=88)
    (auxiliary : Bool) (keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world)
    (echo : GetTokenEchoFirmwareWitness (iretData keyboard.exited) keyboard.after) :
    BiosExecutionPrefix (fun state => state.ip=118)
      (tokenLoopPrefixCount (readByteReg before .dl)+
        (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl)))
      before (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) ∧
      GetTokenIterationPost semantic before (tokenDecisionState echo.out) keyboard.key world echo.after scratch token records finish := by
  have prefixRun := get_token_loop_append_prefix ready entry auxiliary world
  have prefixPost := prefixRun.2.2
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun prefixPost.segments .cs).trans ready.cs
  have middleSs := (congrFun prefixPost.segments .ss).trans ready.ss
  have keyPrefix := get_token_keyboard_decision_prefix keyboard echo prefixPost.represented prefixPost.prefix prefixPost.symbols
    ready.scratchHigh prefixRun.2.1 prefixPost.entry middleCs middleSs
    (by rw [middleSp]; exact ready.lower) (by rw [middleSp]; exact ready.upper)
    (by intro symbol car cdr defined; rw [middleSp]; exact ready.atomicSeparate symbol car cdr defined)
    (by rw [middleSp]; exact ready.tableSeparate)
  have countSame : tokenDecisionCount (readByteReg (tokenLoopPrefixState auxiliary before) .dl)=
      tokenDecisionCount (readByteReg before .dl) := congrArg tokenDecisionCount prefixPost.pending
  have tailPrefix : BiosExecutionPrefix (fun state => state.ip=118)
      (keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))
      (tokenLoopPrefixState auxiliary before) (tokenDecisionState echo.out) world echo.after (.keyboard keyboard.key::echo.events) := by
    rw [← countSame]
    exact keyPrefix.1
  have full := get_token_iteration_execution auxiliary keyboard echo ready.representation ready.prefix ready.symbols ready.scratchHigh
    ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
    ready.lower ready.upper ready.atomicSeparate ready.tableSeparate
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append prefixRun.1 tailPrefix,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_iteration_prefix
