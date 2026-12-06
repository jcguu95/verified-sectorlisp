import SectorLisp.X86.GetTokenScanBackward
import SectorLisp.X86.TokenScanLexeme
import SectorLisp.X86.GetTokenScanFinish

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- The low byte of the actual SI word saved by the last STOSB/XCHG. -/
def tokenSavedByte (st : State) : Byte := BitVec.ofNat 8 (st.regs .si).toNat

/-- A stopping iteration necessarily appends its old pending byte and
saves that same byte in SI. No first-character convention is assumed. -/
theorem get_token_iteration_saved_tail {semantic : AssemblyLisp.EvalState}
    {before out : State} {key : BiosKey} {world after : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (post : GetTokenIterationPost semantic before out key world after scratch token records finish)
    (stop : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)≠88) :
    appendTokenByte (readByteReg before .dl) token=token++[tokenSavedByte out] ∧
      32<(tokenSavedByte out).toNat := by
  have notSpace : ¬(readByteReg before .dl).toNat≤32 := by
    intro space
    have loop : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88 := by
      simp only [tokenDecisionTarget,if_pos space]
    exact stop loop
  have saved : out.regs .si=(getTokenLoopLook before).regs .ax := by
    simpa only [if_neg notSpace] using post.savedCharacter
  have character : readByteReg (getTokenLoopLook before) .al=readByteReg before .dl :=
    readByteReg_write_same before .al _
  have low : tokenSavedByte out=readByteReg before .dl := by
    unfold tokenSavedByte
    rw [saved]
    simpa only [readByteReg,byteRegWord,byteRegHigh,ite_false,Nat.div_one] using character
  rw [low,appendTokenByte,if_neg notSpace]
  exact ⟨rfl,by omega⟩

/-- Arbitrary finite first-stop scans end with the byte actually held in
SI. The induction follows the observed execution's own firmware calls and
remaining input queue; a result or final-character witness is not an input. -/
theorem get_token_scan_saved_character {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {scratch finish count : Nat}
    {token : List Byte} {records : List (Nat × List Byte)} {keys : List BiosKey}
    {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before out world after events) :
    ∃ result, scanToken (readByteReg before .dl) token keys=some result ∧
      (∃ front, result.token=front++[tokenSavedByte out]) ∧ 32<(tokenSavedByte out).toNat := by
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
    rw [keySame] at post
    have nextReady := get_token_iteration_ready (remaining := rest.length) ready post
    by_cases keepScanning : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · have nextEntry : (tokenDecisionState firmware.echo.out).ip=88 := post.entry.trans keepScanning
      obtain ⟨next,nextObserved,lastByte,nonspace⟩ :=
        ih (semantic := keyboardEchoState semantic key) (before := tokenDecisionState firmware.echo.out)
          (world := firmware.echo.after) (token := appendTokenByte (readByteReg before .dl) token)
          nextReady afterInput nextEntry tail
      have tailObserved : scanToken (normalizeEchoByte key.ascii) (appendTokenByte (readByteReg before .dl) token) rest=some next := by
        rw [←post.newCharacter]
        exact nextObserved
      have observed : scanToken (readByteReg before .dl) token (key::rest)=some {next with consumed := next.consumed+1} := by
        rw [scan_token_more (readByteReg before .dl) token key rest keepScanning,tailObserved]
        rfl
      exact ⟨_,observed,lastByte,nonspace⟩
    · have stopped : (tokenDecisionState firmware.echo.out).ip=118 :=
        post.entry.trans (token_decision_stop_target keepScanning)
      obtain ⟨remainingZero,sameOut,sameAfter,tailEmpty⟩ := bios_until_at_stop tail stopped
      cases sameOut
      have saved := get_token_iteration_saved_tail post keepScanning
      exact ⟨_,scan_token_stop _ _ _ _ keepScanning,⟨token,saved.1⟩,saved.2⟩

/-- The real XCHG/RET suffix moves the saved low SI byte into caller AL.
The complete caller post is retained rather than replacing its AX contract. -/
theorem get_token_return_saved_character {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {after : BiosWorld} {scratch finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (post : GetTokenScanReturnPost semantic before stopped out after scratch records finish result)
    (saved : ∃ front, result.token=front++[tokenSavedByte stopped]) :
    ∃ front, result.token=front++[readByteReg out .al] := by
  have character : readByteReg out .al=tokenSavedByte stopped := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,Nat.div_one,tokenSavedByte]
    rw [post.character]
  simpa only [character] using saved

/-- With an empty scanner entry, READ's actual AL40 test agrees exactly
with the semantic singleton-left-parenthesis token. The final-character
fact is proved from raw execution above, not added as a BIOS ABI promise. -/
theorem get_token_reader_left_parenthesis {pending : Byte} {keys : List BiosKey}
    {result : TokenScanResult} {out : State}
    (observed : scanToken pending [] keys=some result)
    (saved : ∃ front, result.token=front++[readByteReg out .al]) :
    readByteReg out .al=40 ↔ result.token=[40] := by
  obtain ⟨front,lastByte⟩ := saved
  have member : readByteReg out .al∈result.token := by
    rw [lastByte]
    apply List.mem_append.mpr
    exact Or.inr (by simp only [List.mem_singleton])
  constructor
  · intro left
    apply (scan_token_left_parenthesis observed).mp
    rw [←left]
    exact member
  · intro single
    rw [single] at member
    simpa only [List.mem_singleton] using member

/-- The caller classification is derived from an arbitrary admitted scan
and the actual suffix post. No saved-character condition is an input. -/
theorem get_token_scan_reader_classification {semantic : AssemblyLisp.EvalState}
    {before stopped out : State} {world after : BiosWorld} {scratch finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent} {result : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions scratch records finish)
    (ready : TokenLoopReady semantic before scratch [] records finish world.keys.length)
    (entry : before.ip=88)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (returned : GetTokenScanReturnPost semantic before stopped out after scratch records finish result) :
    (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) := by
  obtain ⟨computed,computedScan,saved,nonspace⟩ :=
    get_token_scan_saved_character assumptions ready rfl entry run
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  cases same
  have callerSaved := get_token_return_saved_character returned saved
  exact ⟨callerSaved,get_token_reader_left_parenthesis observed callerSaved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_iteration_saved_tail
#print axioms SectorLisp.X86.get_token_scan_saved_character
#print axioms SectorLisp.X86.get_token_return_saved_character
#print axioms SectorLisp.X86.get_token_reader_left_parenthesis

#print axioms SectorLisp.X86.get_token_scan_reader_classification
