import SlispCompiler.Correctness.FullImageTokenObservations
import SlispCompiler.Correctness.FullImageGetTokenRepeatBoundary
import SlispCompiler.Correctness.FullImageGetTokenKeyboardFinishBoundary
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Exact observations and caller AL derived from the actual saved SI byte.
Aided by Muse Spark and Codex. -/
private theorem word_assoc (a b c : Word) : (a+b)+c=a+(b+c) := BitVec.add_assoc a b c
private theorem cursor_progress (cursor : Word) (consumed : Nat) :
    (cursor+2)+BitVec.ofNat 16 (2*consumed) = cursor+BitVec.ofNat 16 (2*(consumed+1)) := by
  rw [show 2*(consumed+1)=2+2*consumed by omega,←BitVec.ofNat_add_ofNat 2 (2*consumed)]
  exact word_assoc _ _ _
private theorem cached_overwrite (semantic : RuntimeEvalState) (first last : Word) :
    fullImageKeyboardCachedSemantic (fullImageKeyboardCachedSemantic semantic first) last =
      fullImageKeyboardCachedSemantic semantic last := rfl

/-- Induction decreases the ACTUAL remaining input list. Every step supplies
its own BIOS execution and NEXT live domain. A successful pure finite scan
constructs a true NUL token/RET, full resources for its final original-key
cache, real remaining queue/teletype, pending byte and original saved caller.
No per-iteration firmware or successful execution history is an input. -/
theorem FullImageTokenKeyboardDomain.scan_boundary_observations {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before limit reserve target scratch world cursor token keys.length)
    (input : world.keys = keys)
    (observed : scanTokenReady (readByteReg before .dl) token keys = some result)
    (saved : 32 < (readByteReg before .dl).toNat → ∃ front, token = front++[BitVec.ofNat 8 (before.regs .si).toNat]) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count before out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit (reserve+2) ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out scratch result.token ∧
      out.ip = loadWord before .ss (before.regs .sp) ∧ out.regs .sp = before.regs .sp+2 ∧
      readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token = front++[readByteReg out .al]) ∧ loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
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
        have future : 1≤rest.length := by
          cases rest with
          | nil => simp [scanTokenReady] at tail
          | cons next rest => simp only [List.length_cons];omega
        obtain ⟨middle,firstCount,firstRequests,first,middleDomain,middleSp,_,middleWord,middleDl,firstCharacters,middleSi,middleBoundary⟩ :=
          current.repeat_boundary compiled future available loop
        have middleObserved : scanTokenReady (readByteReg middle .dl)
            (if (normalizeEchoByte key.ascii).toNat≤32 then token else token++[normalizeEchoByte key.ascii]) rest = some nextResult := by
          rw [middleDl]
          simpa only [appendTokenByte] using tail
        have nextSaved : 32 < (readByteReg middle .dl).toNat → ∃ front,
            (if (normalizeEchoByte key.ascii).toNat≤32 then token else token++[normalizeEchoByte key.ascii]) =
              front++[BitVec.ofNat 8 (middle.regs .si).toNat] := by
          intro nonspace
          rw [middleDl] at nonspace
          rw [ite_eq_right (by omega : ¬ (normalizeEchoByte key.ascii).toNat≤32),middleSi nonspace]
          exact ⟨token,rfl⟩
        obtain ⟨out,count,after,events,requests,finalCursor,run,outPre,outQueue,outToken,ip,sp,dl,bp,remaining,teletype,cursorEq,keyEvents,charEvents,echo,outSaved,outBoundary⟩ :=
          ih middleDomain rfl middleObserved nextSaved
        have finalPre : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic nextResult.cache.word) out limit (reserve+2) := by
          simpa only [cached_overwrite] using outPre
        refine ⟨out,firstCount+count,after,
          (.keyboard key::firstRequests.map BiosEvent.teletype)++events,firstRequests++requests,finalCursor,
          bios_execution_append first run,finalPre,outQueue,outToken,ip.trans middleWord,?_,dl,bp,remaining,?_,?_,?_,?_,?_,outSaved,outBoundary.trans middleBoundary⟩
        · rw [sp,middleSp]
        · rw [teletype]
          simp only [List.append_assoc]
        · rw [cursorEq]
          exact cursor_progress cursor nextResult.consumed
        · rw [fullImageKeyboardEvents_append,fullImageKeyboardEvents_service,keyEvents]
          simp only [List.take_succ_cons,List.singleton_append]
        · rw [fullImageTeletypeCharacters_append,fullImageTeletypeCharacters_service,charEvents,List.map_append]
        · rw [List.map_append,firstCharacters,echo]
          simp only [List.take_succ_cons,List.flatMap_cons,fullImageKeyEchoCharacters]
    · have terminal := (tokenDecision_terminal_iff _ _).mp keep
      have safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat := by have h := current.buffer;omega
      obtain ⟨out,count,requests,run,_,outPre,outQueue,outToken,ip,sp,_,ax,_,bp,dl,characters,_,boundary⟩ :=
        fullCompile_getToken_keyboard_finish_boundary compiled current.resources current.covered current.keyboard current.found current.entry
          current.tokenRep current.high current.destination current.heapScratch current.upper safe (domain.available_stack_boundary_bound (by simp)) available terminal
      rw [scanTokenReady,ite_eq_right keep] at observed
      have same : (⟨token,normalizeEchoByte key.ascii,key,rest,1⟩ : TokenScanResult)=result := Option.some.inj observed
      cases same
      have callerAl : readByteReg out .al = BitVec.ofNat 8 (before.regs .si).toNat := by
        simpa [readByteReg,byteRegWord,byteRegHigh] using congrArg (fun word : Word => BitVec.ofNat 8 word.toNat) ax
      obtain ⟨front,lastByte⟩ := saved terminal.1
      refine ⟨out,count,{world with keys := rest,teletype := world.teletype++requests},
        .keyboard key::requests.map BiosEvent.teletype,requests,cursor+2,run,outPre,outQueue,outToken,ip,sp,dl,bp,rfl,rfl,rfl,
        by simpa using fullImageKeyboardEvents_service key requests,
        fullImageTeletypeCharacters_service key requests,
        by simpa [fullImageKeyEchoCharacters] using characters,⟨front,?_⟩,boundary⟩
      rw [callerAl]
      exact lastByte
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.scan_boundary_observations
