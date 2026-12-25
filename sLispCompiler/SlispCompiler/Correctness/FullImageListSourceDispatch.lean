import SlispCompiler.Correctness.FullImageListBranch
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Actual GetList source closing dispatch; aided by Muse Spark and Codex. -/
/-- Any short delimiter occurring in a computed empty-entry source token
forces its entire lexeme to be that singleton. This includes closing41. -/
theorem scan_token_delimiter_member_iff {pending byte : Byte} {keys : List BiosKey} {result : TokenScanResult}
    (short : byte.toNat≤41) (observed : scanToken pending [] keys=some result) :
    byte∈result.token ↔ result.token=[byte] := by
  constructor
  · intro member
    rcases scan_token_empty_lexeme observed with ⟨singleByte,single,_,_⟩ | ⟨_,names⟩
    · rw [single] at member
      have same : byte=singleByte := by simpa only [List.mem_singleton] using member
      simpa only [←same] using single
    · have impossible := names byte member
      omega
  · intro single
    simp only [single,List.mem_singleton]

/-- The actual returned final character supplies the closing-token test;
no branch flag or successful reader classification is assumed. -/
theorem scan_token_last_delimiter_iff {pending byte : Byte} {keys : List BiosKey} {result : TokenScanResult} {out : State}
    (short : byte.toNat≤41) (observed : scanToken pending [] keys=some result)
    (saved : ∃ front,result.token=front++[readByteReg out .al]) :
    readByteReg out .al=byte ↔ result.token=[byte] := by
  obtain ⟨front,lastByte⟩ := saved
  have member : readByteReg out .al∈result.token := by
    rw [lastByte]
    exact List.mem_append.mpr (Or.inr (by simp))
  constructor
  · intro same
    apply (scan_token_delimiter_member_iff short observed).mp
    rw [←same];exact member
  · intro single
    rw [single] at member
    simpa only [List.mem_singleton] using member

/-- Actual native8 CALL9/finite source/NUL/RET/E9/CMP291/JE293 reaches
NIL371 exactly for source singleton41, otherwise object295. One BIOS endpoint
retains complete source/cache/resources and exact original-key/echo/cursor.
Independent initial caller/input bounds suffice; no child/list success given. -/
theorem fullCompile_list_source_dispatch {text : String} {image : Image}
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
      out.ip = (if result.token=[41] then 371 else 295) ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=41 ↔ result.token=[41]) ∧ loadWord out .ds 0xfffc=loadWord machine .ds 0xfffc ∧ (out.flags.zero=true ↔ result.token=[41]) := by
  obtain ⟨middle,count,after,events,requests,finalCursor,run,middlePre,middleQueue,token,entry,sp,dl,bp,remaining,teletype,
    nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,saved,_,boundary⟩ :=
    fullCompile_read_list_token_entry compiled pre keyboard covered found8 entry8 stackSafe scratchRoom bufferRoom input observed
  have classified : readByteReg middle .al=41 ↔ result.token=[41] :=
    scan_token_last_delimiter_iff (byte := 41) (by decide) observed saved
  obtain ⟨_,cmp,cmpPre,cmpQueue,cmpIp,zero,cmpMemory,cmpSegments,cmpRegs⟩ :=
    fullCompile_list_compare compiled middlePre middleQueue entry
  obtain ⟨_,branch,outPre,outQueue,outIp,outMemory,outSegments,outRegs,outFlags⟩ :=
    fullCompile_list_branch compiled cmpPre cmpQueue cmpIp
  let out := fullImageListBranched (fullImageListCompared middle)
  have memory : out.memory=middle.memory := outMemory.trans cmpMemory
  have segments : out.segments=middle.segments := outSegments.trans cmpSegments
  have regs : out.regs=middle.regs := outRegs.trans cmpRegs
  have zeroSource := zero.trans classified
  have sourceIp : out.ip=(if result.token=[41] then 371 else 295) := by
    rw [outIp]
    by_cases closing : result.token=[41]
    · simp only [ite_eq_left closing,ite_eq_left (zeroSource.mpr closing)]
    · have nonzero : ¬(fullImageListCompared middle).flags.zero=true := fun value => closing (zeroSource.mp value)
      simp only [ite_eq_right closing,ite_eq_right nonzero]
  have outToken : ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token := by
    refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [memory,segments];exact token.bytes i inside
    · rw [memory,segments];exact token.terminator
  have finalDl : readByteReg out .dl=result.pending := by simpa only [readByteReg,regs] using dl
  have finalAl : readByteReg out .al=readByteReg middle .al := by simp only [readByteReg,regs]
  refine ⟨out,count+2,after,events,requests,finalCursor,
    by simpa [Nat.add_assoc] using bios_execution_append run (bios_execution_append cmp branch),
    outPre,outQueue,outToken,sourceIp,?_,finalDl,?_,remaining,teletype,nonempty,lastKey,positive,bounded,suffix,
    cursorEq,keyEvents,charEvents,echo,?_,?_,?_,?_⟩
  · rw [regs];exact sp
  · rw [regs];exact bp
  · rw [finalAl];exact saved
  · rw [finalAl];exact classified
  · change read16 out.memory (physical (out.segments .ds) 0xfffc)=_
    rw [memory,segments];exact boundary
  · rw [show out.flags.zero=(fullImageListCompared middle).flags.zero from congrArg Flags.zero outFlags]
    exact zeroSource
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.scan_token_delimiter_member_iff
#print axioms SlispCompiler.Correctness.scan_token_last_delimiter_iff
#print axioms SlispCompiler.Correctness.fullCompile_list_source_dispatch
