import SlispCompiler.Correctness.FullImageReadSourceCompare
import SlispCompiler.Correctness.FullImageReadBranch
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Full original token call and source-classified READ dispatch.
Aided by Muse Spark and Codex. -/
/-- Original182 reaches288 for source singleton40, otherwise189, preserving
one genuine BIOS trace with the same exact token, resources and observations. -/
theorem fullCompile_read_source_dispatch {text : String} {image : Image}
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
      out.ip = (if result.token=[40] then 288 else 189) ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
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
    remaining,teletype,nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,saved,classify,zeroClassify⟩ :=
    fullCompile_read_source_compare compiled pre keyboard covered stackSafe scratchRoom bufferRoom input observed
  obtain ⟨_,branch,outPre,outQueue,ip,memory,segments,regs,flags⟩ :=
    fullCompile_read_branch compiled middlePre middleQueue entry
  have finalToken : ScratchTokenRep (fullImageReadBranched middle) (32768+4*semantic.eval.data.next) result.token := by
    refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [memory,segments]
      exact token.bytes i inside
    · rw [memory,segments]
      exact token.terminator
  have finalDl : readByteReg (fullImageReadBranched middle) .dl = result.pending := by
    simpa only [readByteReg,regs] using dl
  have finalAl : readByteReg (fullImageReadBranched middle) .al = readByteReg middle .al := by
    simp only [readByteReg,regs]
  have target : (fullImageReadBranched middle).ip=(if result.token=[40] then 288 else 189) := by
    rw [ip]
    by_cases opening : result.token=[40]
    · simp only [ite_eq_left opening,ite_eq_left (zeroClassify.mpr opening)]
    · have nonzero : ¬middle.flags.zero=true := fun value => opening (zeroClassify.mp value)
      simp only [ite_eq_right opening,ite_eq_right nonzero]
  refine ⟨fullImageReadBranched middle,count+1,after,events,requests,finalCursor,
    by simpa using bios_execution_append run branch,outPre,outQueue,finalToken,target,?_,finalDl,?_,
    remaining,teletype,nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,?_,?_,?_⟩
  · rw [regs];exact sp
  · rw [regs];exact bp
  · rw [finalAl];exact saved
  · rw [finalAl];exact classify
  · rw [flags];exact zeroClassify
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_source_dispatch
