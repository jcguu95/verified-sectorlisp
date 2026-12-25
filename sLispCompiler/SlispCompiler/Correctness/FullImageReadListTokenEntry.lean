import SlispCompiler.Correctness.FullImageReadCallTokenReturn
import SlispCompiler.Correctness.FullImageReadListTail
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Actual recursive source token call and GetList dispatch entry.
Aided by Muse Spark and Codex. -/
/-- One actual CALL9/finite source scan/NUL/RET/E9 trace reaches raw291
with original SP/reserve, exact NUL token/cache/pending/remaining input and
key/echo/cursor projections. Current caller/input bounds suffice; neither a
successful child run nor a parsed list endpoint is a premise. -/
theorem fullCompile_read_list_token_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve target : Nat} {world : BiosWorld} {cursor : Word} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 14≤reserve)
    (found8 : lookupLabel image.labels 8=.ok target) (entry8 : machine.ip=BitVec.ofNat 16 (target+12))
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+keys.length+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+keys.length+1 ≤ (loadWord machine .ds 0xfffe).toNat)
    (input : world.keys=keys) (observed : scanToken (readByteReg machine .dl) [] keys=some result) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count machine out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit reserve ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token ∧
      out.ip = 291 ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) ∧ loadWord out .ds 0xfffc=loadWord machine .ds 0xfffc := by
  obtain ⟨middle,count,after,events,requests,finalCursor,run,middlePre,middleQueue,token,entry,sp,dl,bp,remaining,teletype,
    nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,saved,classify,boundary⟩ :=
    fullCompile_read_call_token_return compiled pre keyboard covered found8 entry8 stackSafe scratchRoom bufferRoom input observed
  obtain ⟨last,outPre,outQueue,outIp,memory,segments,regs,_⟩ :=
    fullCompile_read_list_tail compiled middlePre middleQueue found8 entry
  let out := fullImageReadListTail middle target
  have outToken : ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token := by
    refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [memory,segments]
      exact token.bytes i inside
    · rw [memory,segments]
      exact token.terminator
  have outRegs : out.regs=middle.regs := regs
  have finalDl : readByteReg out .dl=result.pending := by simpa only [readByteReg,outRegs] using dl
  have finalAl : readByteReg out .al=readByteReg middle .al := by simp only [readByteReg,outRegs]
  refine ⟨out,count+1,after,events,requests,finalCursor,by simpa using bios_execution_append run last,
    outPre,outQueue,outToken,outIp,?_,finalDl,?_,remaining,teletype,nonempty,lastKey,positive,bounded,suffix,
    cursorEq,keyEvents,charEvents,echo,?_,?_,?_⟩
  · rw [outRegs];exact sp
  · rw [outRegs];exact bp
  · rw [finalAl];exact saved
  · rw [finalAl];exact classify
  · change read16 out.memory (physical (out.segments .ds) 0xfffc)=_
    rw [memory,segments]
    exact boundary
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_list_token_entry
