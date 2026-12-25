import SlispCompiler.Correctness.FullImageReadCompare
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Original token call and actual READ CMP compose at the SAME source/observable endpoint.
Aided by Muse Spark and Codex. -/
/-- Original182 CALL/scanner/NUL/RET followed by real185 CMP reaches187 with
source token, full resources and exact observations. The actual zero flag
classifies singleton40; later READ branches/intern/list remain separate. -/
theorem fullCompile_read_source_compare {text : String} {image : Image}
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
      out.ip = 187 ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) ∧
      (out.flags.zero=true ↔ result.token=[40]) := by
  obtain ⟨middle,count,after,events,requests,finalCursor,run,middlePre,middleQueue,token,entry,sp,dl,bp,
    remaining,teletype,nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,saved,classify⟩ :=
    fullCompile_getToken_source_character compiled pre keyboard covered stackSafe scratchRoom bufferRoom input observed
  obtain ⟨_,compare,outPre,outQueue,ip,zero,memory,segments,regs⟩ :=
    fullCompile_read_compare compiled middlePre middleQueue entry
  have finalToken : ScratchTokenRep (fullImageReadCompared middle) (32768+4*semantic.eval.data.next) result.token := by
    refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [memory,segments]
      exact token.bytes i inside
    · rw [memory,segments]
      exact token.terminator
  have finalDl : readByteReg (fullImageReadCompared middle) .dl = result.pending := by
    simpa only [readByteReg,regs] using dl
  have finalAl : readByteReg (fullImageReadCompared middle) .al = readByteReg middle .al := by
    simp only [readByteReg,regs]
  refine ⟨fullImageReadCompared middle,count+1,after,events,requests,finalCursor,
    by simpa using bios_execution_append run compare,outPre,outQueue,finalToken,ip,?_,finalDl,?_,
    remaining,teletype,nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,?_,?_,zero.trans classify⟩
  · rw [regs];exact sp
  · rw [regs];exact bp
  · rw [finalAl];exact saved
  · rw [finalAl];exact classify
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_source_compare
