import SectorLisp.X86.GetTokenCallerIteration
import SectorLisp.X86.GetTokenScanBackward

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Any actual finite loop88 run ending at first118-or-READ-caller must
compute a scanner result and actually end at118. Induction consumes the real
processed-key queue; each full iteration retains SPorig−2. Thus early READ
return is excluded by proved CPU/firmware frames, not by an endpoint premise.
No finite firmware supply, selected token or recursive machine post is given. -/
theorem get_token_caller_scan_backward {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {scratch finish count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {keys : List BiosKey} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ result, scanToken (readByteReg before .dl) token keys=some result ∧
      GetTokenScanPost semantic before out after scratch records finish result := by
  induction keys generalizing semantic before world token count out after events with
  | nil =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post,nextStack,nextActive⟩ :=
      get_token_caller_until_iteration ready entry stack (assumptions.next supplyReady entry) run
    have queue := post.queue
    rw [input] at queue
    cases queue
  | cons key rest ih =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    obtain ⟨firmware,remaining,tailEvents,countEqual,eventEqual,tail,post,nextStack,nextActive⟩ :=
      get_token_caller_until_iteration ready entry stack (assumptions.next supplyReady entry) run
    have heads : key::rest=firmware.keyboard.key::firmware.echo.after.keys := input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : firmware.keyboard.key=key := equal.1.symm
    have afterInput : firmware.echo.after.keys=rest := equal.2.symm
    rw [keySame] at post
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : (tokenDecisionState firmware.echo.out).ip=88 := post.entry.trans keepScanning
      obtain ⟨next,nextObserved,tailPost⟩ :=
        ih (semantic := keyboardEchoState semantic key) (before := tokenDecisionState firmware.echo.out)
          (world := firmware.echo.after) (token := appendTokenByte (readByteReg before .dl) token)
          nextReady afterInput nextEntry nextStack tail
      have tailObserved : scanToken (normalizeEchoByte key.ascii) (appendTokenByte (readByteReg before .dl) token) rest=some next := by
        rw [← post.newCharacter]
        exact nextObserved
      have observed : scanToken (readByteReg before .dl) token (key::rest)=some {next with consumed := next.consumed+1} := by
        rw [scan_token_more (readByteReg before .dl) token key rest keepScanning,tailObserved]
        rfl
      have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
          loadWord out .ss offset=loadWord before .ss offset := by
        intro offset above bound
        have middleAbove : ((tokenDecisionState firmware.echo.out).regs .sp).toNat≤offset.toNat := by
          rw [post.stack]
          exact above
        exact (tailPost.caller offset middleAbove bound).trans (post.caller offset above bound)
      have finalPost : GetTokenScanPost semantic before out after scratch records finish {next with consumed := next.consumed+1} :=
        ⟨tailPost.entry,tailPost.ready,tailPost.pending,tailPost.cache,tailPost.remaining,
          tailPost.stack.trans post.stack,tailPost.segments.trans post.segments,
          tailPost.direction.trans post.direction,tailPost.interrupt.trans post.interrupt,
          tailPost.trap.trans post.trap,caller,
          by intro reg notAx notDx notSp notBp notSi notDi;
             exact (tailPost.registers reg notAx notDx notSp notBp notSi notDi).trans
               (post.registers reg notAx notDx notSp notBp notSi notDi)⟩
      exact ⟨_,observed,finalPost⟩
    · have stopped : (tokenDecisionState firmware.echo.out).ip=118 := post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail (Or.inl stopped)
      cases sameOut
      cases sameAfter
      have finalReady : TokenLoopReady (keyboardEchoState semantic key) (tokenDecisionState firmware.echo.out)
          scratch (appendTokenByte (readByteReg before .dl) token) records finish firmware.echo.after.keys.length := by
        rw [afterInput]
        exact nextReady
      have finalPost : GetTokenScanPost semantic before (tokenDecisionState firmware.echo.out) firmware.echo.after scratch records finish
          ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,rest,1⟩ :=
        ⟨stopped,finalReady,post.newCharacter,post.cache,afterInput,
          post.stack,post.segments,post.direction,post.interrupt,post.trap,post.caller,post.registers⟩
      exact ⟨_,scan_token_stop _ _ _ _ keepScanning,finalPost⟩

/-- Retarget the SAME actual marker run to first118 after the proved loop
inversion has excluded early caller return. No new execution is chosen. -/
theorem get_token_caller_scan_until {semantic : AssemblyLisp.EvalState} {original before out : State}
    {world after : BiosWorld} {scratch finish count : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} {keys : List BiosKey} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ result : TokenScanResult, scanToken (readByteReg before .dl) token keys=some result ∧
      GetTokenScanPost semantic before out after scratch records finish result ∧
      BiosExecutionUntil (fun state => state.ip=118) count before out world after events ∧
      ¬internCallerBoundary original out := by
  obtain ⟨result,observed,post⟩ := get_token_caller_scan_backward assumptions ready input entry stack run
  have first118 := bios_until_retarget run (fun state hit => Or.inl hit) post.entry
  exact ⟨result,observed,post,first118,
    get_object_internal_depth_active (depth := 2) (by decide) (post.stack.trans stack)⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_scan_backward

#print axioms SectorLisp.X86.get_token_caller_scan_until
