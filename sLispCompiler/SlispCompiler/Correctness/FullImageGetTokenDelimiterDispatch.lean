import SlispCompiler.Correctness.FullImageGetTokenDelimiterBranches
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Both real delimiter comparisons choose finish or repeat without RAM writes.
Aided by Muse Spark and Codex. -/
private theorem token_readonly {before out : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep before scratch token) (memory : out.memory = before.memory)
    (segments : out.segments = before.segments) : TokenPrefixRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  rw [memory,segments]
  exact rep.bytes i inside

/-- Real AL<=41 and DL>41 comparisons form a3/6-step empty-event BIOS trace
with current token, every register, resources and queue at the SAME endpoint.
The actual label22 boundary is derived from successful compiler emission. -/
theorem fullCompile_getToken_delimiter_dispatch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+19))
    (tokenRep : TokenPrefixRep before scratch token) :
    ∃ next out count, lookupLabel image.labels 20 = .ok next ∧ lookupLabel image.labels 22 = .ok (target+40) ∧
      SectorLisp.X86.BiosExecution count before out world world [] ∧
      count = (if (readByteReg before .al).toNat ≤ 41 then 3 else 6) ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      TokenPrefixRep out scratch token ∧
      out.ip = (if (readByteReg before .al).toNat ≤ 41 then BitVec.ofNat 16 (target+40)
        else if 41 < (readByteReg before .dl).toNat then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) ∧
      out.memory = before.memory ∧ out.segments = before.segments ∧ out.regs = before.regs := by
  obtain ⟨actual,next,actualFound,nextFound,finishFound,_,_,_⟩ := fullCompile_getToken_delimiter_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨_,compareBios,comparePre,compareQueue,compareIp,below,compareMemory,compareSegments,compareRegs⟩ :=
    fullCompile_getToken_delimiter_compare compiled pre keyboard found entry
  obtain ⟨middle,_,branchBios,middlePre,middleQueue,middleIp,branchMemory,branchSegments,branchRegs,_⟩ :=
    fullCompile_getToken_delimiter_branch compiled comparePre compareQueue found compareIp
  have first : SectorLisp.X86.BiosExecution 3 before middle world world [] := by
    simpa using bios_execution_append compareBios branchBios
  have firstMemory := branchMemory.trans compareMemory
  have firstSegments := branchSegments.trans compareSegments
  have firstRegs := branchRegs.trans compareRegs
  have firstIp : middle.ip = (if (readByteReg before .al).toNat ≤ 41 then BitVec.ofNat 16 (target+40) else BitVec.ofNat 16 (target+29)) := by
    rw [below] at middleIp
    simpa using middleIp
  by_cases small : (readByteReg before .al).toNat ≤ 41
  · refine ⟨next,middle,3,nextFound,finishFound,first,by simp [small],middlePre,middleQueue,
      token_readonly tokenRep firstMemory firstSegments,?_,firstMemory,firstSegments,firstRegs⟩
    simpa [small] using firstIp
  · have continueIp : middle.ip = BitVec.ofNat 16 (target+29) := by simpa [small] using firstIp
    obtain ⟨_,lastCompareBios,lastComparePre,lastCompareQueue,lastCompareIp,above,lastCompareMemory,lastCompareSegments,lastCompareRegs⟩ :=
      fullCompile_getToken_look_paren_compare compiled middlePre middleQueue found continueIp
    obtain ⟨actualNext,out,actualNextFound,_,lastBranchBios,outPre,outQueue,outIp,lastMemory,lastSegments,lastRegs,_⟩ :=
      fullCompile_getToken_look_paren_branch compiled lastComparePre lastCompareQueue found lastCompareIp
    have nextEq : actualNext = next := by rw [nextFound] at actualNextFound;exact (Except.ok.inj actualNextFound).symm
    subst actualNext
    have last : SectorLisp.X86.BiosExecution 3 middle out world world [] := by
      simpa using bios_execution_append lastCompareBios lastBranchBios
    have finalMemory := lastMemory.trans (lastCompareMemory.trans firstMemory)
    have finalSegments := lastSegments.trans (lastCompareSegments.trans firstSegments)
    have finalRegs := lastRegs.trans (lastCompareRegs.trans firstRegs)
    have finalIp : out.ip = (if 41 < (readByteReg before .dl).toNat then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+40)) := by
      rw [above] at outIp
      have currentDl : readByteReg middle .dl = readByteReg before .dl := by
        simp only [readByteReg,firstRegs]
      rw [currentDl] at outIp
      simpa using outIp
    refine ⟨next,out,6,nextFound,finishFound,by simpa using bios_execution_append first last,
      by simp [small],outPre,outQueue,token_readonly tokenRep finalMemory finalSegments,?_,
      finalMemory,finalSegments,finalRegs⟩
    simpa [small] using finalIp
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_delimiter_dispatch
