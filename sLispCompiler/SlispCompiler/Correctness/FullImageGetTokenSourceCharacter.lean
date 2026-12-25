import SlispCompiler.Correctness.FullImageGetTokenSourceSavedDomain
import SlispCompiler.Correctness.FullImageGetTokenScanSavedObservations
import SectorLisp.X86.TokenScanLexeme
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Exact cursor and observable input/echo for the complete original READ token call.
Aided by Muse Spark and Codex. -/
private theorem word_sub_add_two (value : Word) : value-2+2=value := by bv_decide

/-- The source lexeme theorem converts the ACTUAL last byte into READ's test. -/
private theorem caller_left_parenthesis {pending : Byte} {keys : List BiosKey}
    {result : TokenScanResult} {out : State}
    (observed : scanToken pending [] keys=some result)
    (saved : ∃ front, result.token=front++[readByteReg out .al]) :
    readByteReg out .al=40 ↔ result.token=[40] := by
  obtain ⟨front,lastByte⟩ := saved
  have member : readByteReg out .al∈result.token := by
    rw [lastByte]
    exact List.mem_append.mpr (Or.inr (by simp))
  constructor
  · intro left
    apply (scan_token_left_parenthesis observed).mp
    rw [←left]
    exact member
  · intro single
    rw [single] at member
    simpa only [List.mem_singleton] using member

/-- Every successful ORIGINAL finite source scan constructs the complete
actual raw182 CALL/patch/native scanner/NUL/RET BIOS execution to185.
The genuine CALL charge is fully restored, with exact source token/cache/
pending/remaining input and full compiler resources at the SAME endpoint.
Bounds are independent initial stack/buffer/scratch/input facts; no successful
firmware or scanner execution is supplied. This closes GetToken, not the
following READ/intern/list parser or the full end-to-end agreed exit. -/
theorem fullCompile_getToken_source_character {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 14≤reserve)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+keys.length+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+keys.length+1 ≤ (loadWord machine .ds 0xfffe).toNat)
    (input : world.keys=keys) (observed : scanToken (readByteReg machine .dl) [] keys=some result) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count machine out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit reserve ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token ∧
      out.ip = 185 ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) := by
  obtain ⟨target,entered,initialCount,initial,_,domain,pending,initialSp,saved,initialSaved⟩ :=
    fullCompile_getToken_source_saved_domain compiled pre keyboard covered stackSafe scratchRoom bufferRoom
  have mapped : FullImageTokenKeyboardDomain image semantic entered limit (reserve-2) target (32768+4*semantic.eval.data.next)
      world cursor (appendTokenByte (readByteReg entered .dl) []) keys.length := by rw [pending];exact domain
  have mappedScan : scanToken (readByteReg entered .dl) [] keys=some result := by rw [pending];exact observed
  have shifted : scanTokenReady (readByteReg entered .dl) (appendTokenByte (readByteReg entered .dl) []) keys=some result := by
    rw [scanTokenReady_source];exact mappedScan
  have currentSaved : 32 < (readByteReg entered .dl).toNat → ∃ front,
      appendTokenByte (readByteReg entered .dl) [] = front++[BitVec.ofNat 8 (entered.regs .si).toNat] := by
    rw [pending]
    exact initialSaved
  obtain ⟨out,count,after,events,requests,finalCursor,run,outPre,outQueue,outToken,ip,sp,dl,bp,remaining,teletype,
    cursorEq,keyEvents,charEvents,echo,outSaved⟩ := mapped.scan_saved_observations compiled input shifted currentSaved
  have tailProperties := scan_token_tail_properties observed
  have consumption := scan_token_consumed observed
  have charged : reserve-2+2=reserve := by omega
  have returnedPre : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit reserve := by
    simpa only [charged] using outPre
  have returnedSp : out.regs .sp = machine.regs .sp := by rw [sp,initialSp];exact word_sub_add_two _
  exact ⟨out,initialCount+count,after,events,requests,finalCursor,
    by simpa using bios_execution_append initial run,returnedPre,outQueue,outToken,ip.trans saved,returnedSp,
    dl,bp,remaining,teletype,tailProperties.1,tailProperties.2.2,consumption.1,consumption.2.1,consumption.2.2,
    cursorEq,keyEvents,charEvents,echo,outSaved,caller_left_parenthesis observed outSaved⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_character
