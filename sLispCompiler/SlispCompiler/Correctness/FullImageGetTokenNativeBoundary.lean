import SlispCompiler.Correctness.FullImageGetTokenNativeBoundaryDomain
import SlispCompiler.Correctness.FullImageGetTokenScanBoundaryObservations
import SectorLisp.X86.TokenScanLexeme
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Exact cursor and observable input/echo for any genuine native9 token call.
Aided by Muse Spark and Codex. -/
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

/-- Every successful finite source scan at actual native9 constructs its
real guard/initialization/scanner/NUL/RET BIOS execution to the saved caller.
The near CALL charge is restored by actual RET, with exact source token/cache/
pending/remaining input and full compiler resources at the SAME endpoint.
Bounds are independent current stack/buffer/scratch/input facts; no successful
firmware or scanner execution is supplied. This closes GetToken, not the
following READ/intern/list parser or the full end-to-end agreed exit. -/
theorem fullCompile_getToken_native_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve nativeTarget : Nat} {world : BiosWorld} {cursor : Word} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 12≤reserve)
    (found9 : lookupLabel image.labels 9=.ok nativeTarget) (entry9 : machine.ip=BitVec.ofNat 16 nativeTarget)
    (returnRoom : (machine.regs .sp).toNat+3<32768)
    (stackSafe : (loadWord machine .ds 0xfffc).toNat ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+keys.length+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+keys.length+1 ≤ (loadWord machine .ds 0xfffe).toNat)
    (input : world.keys=keys) (observed : scanToken (readByteReg machine .dl) [] keys=some result) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count machine out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit (reserve+2) ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token ∧
      out.ip = loadWord machine .ss (machine.regs .sp) ∧ out.regs .sp = machine.regs .sp+2 ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) ∧ loadWord out .ds 0xfffc=loadWord machine .ds 0xfffc := by
  have sourceConsumed := scan_token_consumed observed
  have future : 1≤keys.length := by omega
  obtain ⟨target,entered,initialCount,initial,_,domain,pending,initialSp,saved,initialSaved,initialBoundary⟩ :=
    fullCompile_getToken_native_boundary_domain compiled pre keyboard covered found9 entry9 returnRoom future stackSafe scratchRoom bufferRoom
  have mapped : FullImageTokenKeyboardDomain image semantic entered limit reserve target (32768+4*semantic.eval.data.next)
      world cursor (appendTokenByte (readByteReg entered .dl) []) keys.length := by rw [pending];exact domain
  have mappedScan : scanToken (readByteReg entered .dl) [] keys=some result := by rw [pending];exact observed
  have shifted : scanTokenReady (readByteReg entered .dl) (appendTokenByte (readByteReg entered .dl) []) keys=some result := by
    rw [scanTokenReady_source];exact mappedScan
  have currentSaved : 32 < (readByteReg entered .dl).toNat → ∃ front,
      appendTokenByte (readByteReg entered .dl) [] = front++[BitVec.ofNat 8 (entered.regs .si).toNat] := by
    rw [pending]
    exact initialSaved
  obtain ⟨out,count,after,events,requests,finalCursor,run,outPre,outQueue,outToken,ip,sp,dl,bp,remaining,teletype,
    cursorEq,keyEvents,charEvents,echo,outSaved,outBoundary⟩ := mapped.scan_boundary_observations compiled input shifted currentSaved
  have tailProperties := scan_token_tail_properties observed
  have consumption := scan_token_consumed observed
  have returnedSp : out.regs .sp=machine.regs .sp+2 := by rw [sp,initialSp]
  exact ⟨out,initialCount+count,after,events,requests,finalCursor,
    by simpa using bios_execution_append initial run,outPre,outQueue,outToken,ip.trans saved,returnedSp,
    dl,bp,remaining,teletype,tailProperties.1,tailProperties.2.2,consumption.1,consumption.2.1,consumption.2.2,
    cursorEq,keyEvents,charEvents,echo,outSaved,caller_left_parenthesis observed outSaved,outBoundary.trans initialBoundary⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_boundary
