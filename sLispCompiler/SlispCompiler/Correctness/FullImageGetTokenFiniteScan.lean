import SlispCompiler.Correctness.FullImageGetTokenReadyScan
import SlispCompiler.Correctness.FullImageGetTokenRepeatPending
import SlispCompiler.Correctness.FullImageGetTokenKeyboardFinish
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Finite original-scanner result constructs a full actual BIOS near return.
Aided by Muse Spark and Codex. -/
private theorem cached_overwrite (semantic : RuntimeEvalState) (first last : Word) :
    fullImageKeyboardCachedSemantic (fullImageKeyboardCachedSemantic semantic first) last =
      fullImageKeyboardCachedSemantic semantic last := rfl

/-- Induction decreases the ACTUAL remaining input list. Every step supplies
its own BIOS execution and NEXT live domain. A successful pure finite scan
constructs a true NUL token/RET, full resources for its final original-key
cache, real remaining queue/teletype, pending byte and original saved caller.
No per-iteration firmware or successful execution history is an input. -/
theorem FullImageTokenKeyboardDomain.scan_forward {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before limit reserve target scratch world cursor token keys.length)
    (input : world.keys = keys)
    (observed : scanTokenReady (readByteReg before .dl) token keys = some result) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count before out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit (reserve+2) ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out scratch result.token ∧
      out.ip = loadWord before .ss (before.regs .sp) ∧ out.regs .sp = before.regs .sp+2 ∧
      readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests := by
  induction keys generalizing semantic before world cursor token result with
  | nil => simp [scanTokenReady] at observed
  | cons key rest ih =>
    have available : world.keys = key::rest := input
    have current : FullImageTokenKeyboardDomain image semantic before limit reserve target scratch world cursor token (rest.length+1) := by
      simpa only [List.length_cons] using domain
    by_cases keep : tokenDecisionTarget (readByteReg before .dl) (normalizeEchoByte key.ascii)=88
    · cases tail : scanTokenReady (normalizeEchoByte key.ascii) (appendTokenByte (normalizeEchoByte key.ascii) token) rest with
      | none => simp [scanTokenReady,keep,tail] at observed
      | some nextResult =>
        have same : {nextResult with consumed := nextResult.consumed+1}=result := by
          simpa [scanTokenReady,keep,tail] using observed
        cases same
        have loop := (tokenDecision_loop_iff _ _).mp keep
        obtain ⟨middle,firstCount,firstRequests,first,middleDomain,middleSp,_,middleWord,middleDl,_⟩ :=
          current.repeat_pending compiled available loop
        have middleObserved : scanTokenReady (readByteReg middle .dl)
            (if (normalizeEchoByte key.ascii).toNat≤32 then token else token++[normalizeEchoByte key.ascii]) rest = some nextResult := by
          rw [middleDl]
          simpa only [appendTokenByte] using tail
        obtain ⟨out,count,after,events,requests,finalCursor,run,outPre,outQueue,outToken,ip,sp,dl,bp,remaining,teletype⟩ :=
          ih middleDomain rfl middleObserved
        have finalPre : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic nextResult.cache.word) out limit (reserve+2) := by
          simpa only [cached_overwrite] using outPre
        refine ⟨out,firstCount+count,after,
          (.keyboard key::firstRequests.map BiosEvent.teletype)++events,firstRequests++requests,finalCursor,
          bios_execution_append first run,finalPre,outQueue,outToken,ip.trans middleWord,?_,dl,bp,remaining,?_⟩
        · rw [sp,middleSp]
        · rw [teletype]
          simp only [List.append_assoc]
    · have terminal := (tokenDecision_terminal_iff _ _).mp keep
      have safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat := by have h := current.buffer;omega
      obtain ⟨out,count,requests,run,_,outPre,outQueue,outToken,ip,sp,_,_,_,bp,dl,_,_⟩ :=
        fullCompile_getToken_keyboard_finish compiled current.resources current.covered current.keyboard current.found current.entry
          current.tokenRep current.high current.destination current.heapScratch current.upper safe available terminal
      rw [scanTokenReady,if_neg keep] at observed
      have same : (⟨token,normalizeEchoByte key.ascii,key,rest,1⟩ : TokenScanResult)=result := Option.some.inj observed
      cases same
      exact ⟨out,count,{world with keys := rest,teletype := world.teletype++requests},
        .keyboard key::requests.map BiosEvent.teletype,requests,cursor+2,run,outPre,outQueue,outToken,ip,sp,dl,bp,rfl,rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.scan_forward
