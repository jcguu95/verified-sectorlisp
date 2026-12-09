import SectorLisp.X86.TokenScanFirmware
import SectorLisp.X86.TokenScanControl

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Postcondition at the actual NUL-store entry118. Complete resources are
retained for that store/RET; the semantic result fixes token, pending key,
original cached key and the actual remaining input. -/
structure GetTokenScanPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (after : BiosWorld) (scratch : Nat) (records : List (Nat × List Byte)) (finish : Nat)
    (result : TokenScanResult) : Prop where
  entry : out.ip=118
  ready : TokenLoopReady (keyboardEchoState semantic result.cache) out scratch result.token records finish after.keys.length
  pending : readByteReg out .dl=result.pending
  cache : out.regs .bp=result.cache.word
  remaining : after.keys=result.remaining
  stack : out.regs .sp=before.regs .sp
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg

/-- A computed successful finite scanner and explicit BIOS supply produce
an actual decoded machine run88→118. Induction decreases the actual input
queue; every iteration obtains real finite firmware paths/ABI and derives
its RAM/output frame. There is no successful interpreter run hypothesis.
This is the forward construction; arbitrary admitted-trace inversion remains
separate from this theorem. -/
theorem get_token_scan_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {keys : List BiosKey} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88)
    (observed : scanToken (readByteReg before .dl) token keys=some result) :
    ∃ count out after events, ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after events ∧
      GetTokenScanPost semantic before out after scratch records finish result := by
  induction keys generalizing semantic before world token result with
  | nil => simp [scanToken] at observed
  | cons key rest ih =>
    have supplyReady : TokenLoopReady semantic before scratch token records finish world.keys.length := by
      rw [input]
      exact ready
    have available : world.keys≠[] := by rw [input]; simp
    let firmware := supply.next supplyReady entry available
    have iteration := get_token_iteration_execution firmware.auxiliary firmware.keyboard firmware.echo
      ready.representation ready.prefix ready.symbols ready.scratchHigh ready.destination (token_loop_ready_room ready)
      ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss ready.lower ready.upper
      ready.atomicSeparate ready.tableSeparate
    have post := iteration.2.2
    have heads : key::rest=firmware.keyboard.key::firmware.echo.after.keys := input.symm.trans post.queue
    have equal := List.cons.inj heads
    have keySame : firmware.keyboard.key=key := equal.1.symm
    have afterInput : firmware.echo.after.keys=rest := equal.2.symm
    rw [keySame] at post
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · rw [scan_token_more (readByteReg before .dl) token key rest keepScanning] at observed
      cases tail : scanToken (normalizeEchoByte key.ascii) (appendTokenByte (readByteReg before .dl) token) rest with
      | none => simp [tail] at observed
      | some next =>
        have same : {next with consumed := next.consumed+1}=result := by simpa [tail] using observed
        cases same
        have nextEntry : (tokenDecisionState firmware.echo.out).ip=88 := post.entry.trans keepScanning
        have nextObserved : scanToken (readByteReg (tokenDecisionState firmware.echo.out) .dl)
            (appendTokenByte (readByteReg before .dl) token) rest=some next := by
          rw [post.newCharacter]
          exact tail
        obtain ⟨tailCount,out,after,tailEvents,tailSteps,tailBios,tailPost⟩ :=
          ih (semantic := keyboardEchoState semantic key) (before := tokenDecisionState firmware.echo.out)
            (world := firmware.echo.after) (token := appendTokenByte (readByteReg before .dl) token)
            (result := next) nextReady afterInput nextEntry nextObserved
        have run := bios_execution_append iteration.2.1 tailBios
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
        exact ⟨_,out,after,_,bios_execution_steps run,run,finalPost⟩
    · rw [scan_token_stop (readByteReg before .dl) token key rest keepScanning] at observed
      have same := Option.some.inj observed
      cases same
      have finalReady : TokenLoopReady (keyboardEchoState semantic key) (tokenDecisionState firmware.echo.out)
          scratch (appendTokenByte (readByteReg before .dl) token) records finish firmware.echo.after.keys.length := by
        rw [afterInput]
        exact nextReady
      have finalPost : GetTokenScanPost semantic before (tokenDecisionState firmware.echo.out) firmware.echo.after scratch records finish
          ⟨appendTokenByte (readByteReg before .dl) token,normalizeEchoByte key.ascii,key,rest,1⟩ :=
        ⟨post.entry.trans (token_decision_stop_target keepScanning),finalReady,post.newCharacter,post.cache,afterInput,
          post.stack,post.segments,post.direction,post.interrupt,post.trap,post.caller,post.registers⟩
      exact ⟨_,_,_,_,iteration.1,iteration.2.1,finalPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_scan_forward
