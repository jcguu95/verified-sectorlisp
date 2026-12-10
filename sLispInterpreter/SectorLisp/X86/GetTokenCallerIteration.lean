import SectorLisp.X86.GetTokenCallerPrefix
import SectorLisp.X86.GetTokenCallerKeyboardDecision
import SectorLisp.X86.GetTokenIterationInversion
import SectorLisp.X86.TokenScanFirmware

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- One full actual88 iteration before the first118-or-READ-caller marker.
The real XOR AF and keyboard/echo firmware are extracted from the SAME trace.
Initial resource/ABI conditions derive appended token, processed key/cache,
normalized DL,88/118 target and full caller/memory frames. SPorig−2 is an
output frame and prevents an early caller return; endpoint118 is not assumed. -/
theorem get_token_caller_until_iteration {semantic : AssemblyLisp.EvalState} {count : Nat} {original before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (assumption : TokenIterationFirmwareAssumption before world)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ (firmware : TokenIterationFirmware before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=tokenLoopPrefixCount (readByteReg before .dl)+
        (firmware.keyboard.firmwareCount+2+firmware.echo.count+tokenDecisionCount (readByteReg before .dl))+remaining ∧
      events=(.keyboard firmware.keyboard.key::firmware.echo.events)++tailEvents ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (tokenDecisionState firmware.echo.out) out firmware.echo.after after tailEvents ∧
      GetTokenIterationPost semantic before (tokenDecisionState firmware.echo.out) firmware.keyboard.key
        world firmware.echo.after scratch token records finish ∧
      (tokenDecisionState firmware.echo.out).regs .sp=original.regs .sp-2 ∧
      ¬internCallerBoundary original (tokenDecisionState firmware.echo.out) := by
  obtain ⟨auxiliary,keyCount,prefixEqual,keyTail,prefixCode,prefixPost⟩ := get_token_caller_until_prefix ready entry stack run
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun prefixPost.segments .cs).trans ready.cs
  have middleSs := (congrFun prefixPost.segments .ss).trans ready.ss
  obtain ⟨keyboard,echo,remaining,tailEvents,keyEqual,eventEqual,keyPrefix,tail,keyPost,keyStack,keyActive⟩ :=
    get_token_caller_until_keyboard_decision prefixPost.represented prefixPost.prefix prefixPost.symbols ready.scratchHigh
      prefixCode prefixPost.entry (middleSp.trans stack) middleCs middleSs
      (by rw [middleSp]; exact ready.lower) (by rw [middleSp]; exact ready.upper)
      (by intro symbol car cdr defined; rw [middleSp]; exact ready.atomicSeparate symbol car cdr defined)
      (by rw [middleSp]; exact ready.tableSeparate)
      (assumption.keyboard auxiliary) (assumption.echo auxiliary) (assumption.echoCr auxiliary) keyTail
  have countSame : tokenDecisionCount (readByteReg (tokenLoopPrefixState auxiliary before) .dl)=
      tokenDecisionCount (readByteReg before .dl) := congrArg tokenDecisionCount prefixPost.pending
  rw [countSame] at keyEqual
  have full := get_token_iteration_execution auxiliary keyboard echo ready.representation ready.prefix ready.symbols
    ready.scratchHigh ready.destination (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward
    ready.cs ready.es ready.ss ready.lower ready.upper ready.atomicSeparate ready.tableSeparate
  exact ⟨⟨auxiliary,keyboard,echo⟩,remaining,tailEvents,by
    change count=tokenLoopPrefixCount (readByteReg before .dl)+(keyboard.firmwareCount+2+echo.count+tokenDecisionCount (readByteReg before .dl))+remaining
    omega,eventEqual,tail,full.2.2,keyStack,keyActive⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_iteration
