import SectorLisp.X86.GetTokenTracePrefix
import SectorLisp.X86.GetTokenKeyboardDecisionInversion
import SectorLisp.X86.TokenScanFirmware

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Independent ABI conditions at actual reachable interpreter/BIOS
boundaries. The observed raw trace supplies finite handler executions.
This contract supplies preservation only, never a token or interpreter run. -/
structure TokenIterationFirmwareAssumption (before : State) (world : BiosWorld) : Prop where
  keyboard : ∀ auxiliary, KeyboardFirmwareAssumption (tokenLoopPrefixState auxiliary before) world
  echo : ∀ auxiliary (keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world),
    TeletypeFirmwareAssumption (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after
  echoCr : ∀ auxiliary (keyboard : KeyboardFirmwareWitness (tokenLoopPrefixState auxiliary before) world),
    readByteReg (iretData keyboard.exited) .al=BitVec.ofNat 8 13 →
    ∀ (first : TeletypeFirmwareWitness (putCharRequestState (getTokenEchoCall (iretData keyboard.exited))) keyboard.after)
      (echoAuxiliary : Bool),
    TeletypeFirmwareAssumption (putCharRequestState (putCharLfStart echoAuxiliary first.exited)) first.after

/-- Invert one full actual88 iteration. The real XOR AF, keyboard and echo
witnesses come from the raw execution. Appending pending DL, updating cache,
normalizing the processed key and the88/118 decision follow from the same
machine witnesses; all remaining raw execution and events are retained. -/
theorem get_token_trace_iteration {semantic : AssemblyLisp.EvalState} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stop : out.ip=118)
    (assumption : TokenIterationFirmwareAssumption before world)
    (run : BiosExecution count before out world after events) :
    ∃ (firmware : TokenIterationFirmware before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=tokenLoopPrefixCount (readByteReg before .dl)+
        (firmware.keyboard.firmwareCount+2+firmware.echo.count+tokenDecisionCount (readByteReg before .dl))+remaining ∧
      events=(.keyboard firmware.keyboard.key::firmware.echo.events)++tailEvents ∧
      BiosExecution remaining (tokenDecisionState firmware.echo.out) out firmware.echo.after after tailEvents ∧
      GetTokenIterationPost semantic before (tokenDecisionState firmware.echo.out) firmware.keyboard.key
        world firmware.echo.after scratch token records finish := by
  obtain ⟨auxiliary,keyCount,prefixEqual,keyTail,prefixCode,prefixPost⟩ := get_token_trace_prefix ready entry stop run
  have middleSp : (tokenLoopPrefixState auxiliary before).regs .sp=before.regs .sp :=
    prefixPost.registers .sp (by decide) (by decide) (by decide)
  have middleCs := (congrFun prefixPost.segments .cs).trans ready.cs
  have middleSs := (congrFun prefixPost.segments .ss).trans ready.ss
  obtain ⟨keyboard,echo,remaining,tailEvents,keyEqual,eventEqual,tail,keyPost⟩ :=
    get_token_trace_keyboard_decision prefixPost.represented prefixPost.prefix prefixPost.symbols ready.scratchHigh
      prefixCode prefixPost.entry stop middleCs middleSs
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
    omega,eventEqual,tail,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_trace_iteration
