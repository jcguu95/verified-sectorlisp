import SectorLisp.X86.TokenIterationEvents
import SectorLisp.X86.GetTokenScanBackward
import SectorLisp.AssemblyReadWorld

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Any admitted finite first118 scan computes its token and the complete
ordered key/echo sequence from its own consumed input prefix. The firmware
witnesses are extracted from that same run. Its final lookahead key is echoed,
and a CR contributes two requests. No proposed trace is a premise. -/
theorem get_token_scan_events_backward {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {scratch finish count : Nat}
    {token : List Byte} {records : List (Nat × List Byte)} {keys : List BiosKey}
    {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys = keys) (entry : before.ip = 88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) token keys = some result ∧
      events = (keys.take result.consumed).flatMap
        (AssemblyReader.keyEvents (tokenReaderContext before)) := by
  induction keys generalizing semantic before world token count out after events with
  | nil =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_iteration ready entry (bios_until_stopped run)
        (assumptions.next supplyReady entry) run
    have queue := post.queue
    rw [input] at queue
    cases queue
  | cons key rest ih =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post⟩ :=
      get_token_until_iteration ready entry (bios_until_stopped run)
        (assumptions.next supplyReady entry) run
    have iterationEvents := get_token_iteration_events ready entry firmware
    have heads : key :: rest = firmware.keyboard.key :: firmware.echo.after.keys :=
      input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : firmware.keyboard.key = key := equal.1.symm
    have afterInput : firmware.echo.after.keys = rest := equal.2.symm
    rw [keySame] at post iterationEvents eventEqual
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    have contextSame := get_token_iteration_context post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl)
        (normalizeEchoByte key.ascii) = 88
    · have nextEntry : (tokenDecisionState firmware.echo.out).ip = 88 := post.entry.trans keepScanning
      obtain ⟨next,nextObserved,tailEventEqual⟩ :=
        ih (semantic := keyboardEchoState semantic key)
          (before := tokenDecisionState firmware.echo.out) (world := firmware.echo.after)
          (token := appendTokenByte (readByteReg before .dl) token)
          nextReady afterInput nextEntry tail
      have tailObserved : scanToken (normalizeEchoByte key.ascii)
          (appendTokenByte (readByteReg before .dl) token) rest = some next := by
        rw [← post.newCharacter]
        exact nextObserved
      have observed : scanToken (readByteReg before .dl) token (key :: rest) =
          some {next with consumed := next.consumed+1} := by
        rw [scan_token_more (readByteReg before .dl) token key rest keepScanning,tailObserved]
        rfl
      refine ⟨_,observed,?_⟩
      change events = AssemblyReader.keyEvents (tokenReaderContext before) key ++
        (rest.take next.consumed).flatMap (AssemblyReader.keyEvents (tokenReaderContext before))
      rw [eventEqual,iterationEvents,tailEventEqual,contextSame]
    · have stopped : (tokenDecisionState firmware.echo.out).ip = 118 :=
        post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail stopped
      refine ⟨_,scan_token_stop _ _ _ _ keepScanning,?_⟩
      change events = AssemblyReader.keyEvents (tokenReaderContext before) key ++ []
      rw [eventEqual,tailEmpty,iterationEvents]

/-- A supplied scanner equation is checked against the result computed from
execution. It selects no trace and cannot change the actual output events. -/
theorem get_token_scan_events {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {scratch finish count : Nat}
    {token : List Byte} {records : List (Nat × List Byte)} {events : List BiosEvent}
    {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip = 88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before out world after events)
    (observed : scanToken (readByteReg before .dl) token world.keys = some result) :
    events = (world.keys.take result.consumed).flatMap
      (AssemblyReader.keyEvents (tokenReaderContext before)) := by
  obtain ⟨computed,computedScan,trace⟩ :=
    get_token_scan_events_backward assumptions ready rfl entry run
  have same : computed = result := Option.some.inj (computedScan.symm.trans observed)
  simpa only [same] using trace

/-- Exact request-log and queue result of the actual first118 scan. BIOS
world agreement follows from replaying the proved events, rather than being
added to the firmware ABI or assumed from the scanner's remaining queue. -/
theorem get_token_scan_world {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {scratch finish count : Nat}
    {token : List Byte} {records : List (Nat × List Byte)} {events : List BiosEvent}
    {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish world.keys.length)
    (entry : before.ip = 88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before out world after events)
    (observed : scanToken (readByteReg before .dl) token world.keys = some result) :
    after = ⟨result.remaining,world.teletype ++
      (world.keys.take result.consumed).flatMap
        (AssemblyReader.keyRequests (tokenReaderContext before))⟩ := by
  have trace := get_token_scan_events assumptions ready entry run observed
  have consumed := scan_token_consumed observed
  have prefixRun := AssemblyReader.key_prefix_observed (tokenReaderContext before)
    (world.keys.take result.consumed) (world.keys.drop result.consumed) world.teletype
  have replay : observeBiosEvents world events = some
      ⟨result.remaining,world.teletype ++ (world.keys.take result.consumed).flatMap
        (AssemblyReader.keyRequests (tokenReaderContext before))⟩ := by
    rw [trace]
    simpa [List.take_append_drop,consumed.2.2] using prefixRun
  exact Option.some.inj ((bios_execution_observed (bios_until_raw run)).symm.trans replay)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_scan_events_backward
#print axioms SectorLisp.X86.get_token_scan_events
#print axioms SectorLisp.X86.get_token_scan_world
