import SectorLisp.X86.GetTokenIterationLowerFrame
import SectorLisp.X86.GetTokenScanBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Every admitted finite first-stop scan preserves arbitrary low boot
bytes. Induction follows the original input queue and the observed execution's
own firmware witnesses; it does not assume a semantic result, final zero byte,
machine IH or a preselected successful scanner run. -/
theorem get_token_scan_lower_frame {semantic : AssemblyLisp.EvalState} {before out : State}
    {world after : BiosWorld} {scratch finish count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {keys : List BiosKey} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before out world after events)
    {point : Address} (protection : TokenLowerProtected before point) :
    out.memory point=before.memory point := by
  induction keys generalizing semantic before world token count out after events with
  | nil =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_iteration ready entry (bios_until_stopped run) (assumptions.next supplyReady entry) run
    have queue := post.queue
    rw [input] at queue
    cases queue
  | cons key rest ih =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_iteration ready entry (bios_until_stopped run) (assumptions.next supplyReady entry) run
    have heads : key::rest=firmware.keyboard.key::firmware.echo.after.keys := input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : firmware.keyboard.key=key := equal.1.symm
    have afterInput : firmware.echo.after.keys=rest := equal.2.symm
    have iterationByte := get_token_iteration_lower_frame ready entry firmware.auxiliary
      firmware.keyboard firmware.echo protection
    rw [keySame] at post
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : (tokenDecisionState firmware.echo.out).ip=88 := post.entry.trans keepScanning
      have protectedNext : TokenLowerProtected (tokenDecisionState firmware.echo.out) point := by
        unfold TokenLowerProtected
        rw [post.stack]
        exact protection
      have tailByte := ih (semantic := keyboardEchoState semantic key) (before := tokenDecisionState firmware.echo.out)
        (world := firmware.echo.after) (token := appendTokenByte (readByteReg before .dl) token)
        nextReady afterInput nextEntry tail protectedNext
      exact tailByte.trans iterationByte
    · have stopped : (tokenDecisionState firmware.echo.out).ip=118 :=
        post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail stopped
      cases sameOut
      exact iterationByte

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_scan_lower_frame
