import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternSearchRepresentation
import SectorLisp.X86.InternOrderedSearch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem intern_found_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

private theorem intern_found_word_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

structure InternFoundProcedurePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch symbol : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  representation : EvalMemoryRep (internPreparedState semantic before) out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax = encodePtr (.atom symbol)
  resultBound : symbol < 32768
  restoredFrontier : out.regs .cx = before.regs .cx
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  registers : ∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → reg ≠ .bp →
    out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Complete actual Intern189 execution for an existing name: true PUSH CX,
MOV/SUB/INC/XOR count preparation, finite ordered first-match candidate search,
POPCX and caller RET. One count is derived before quantifying over all admitted
prefix AF choices, and every trace restores the real CX frontier and full
heap/atomic/cache/token/symbol/caller representation. No successful machine
lookup, primitive output or recursive machine hypothesis is assumed.
The existing semantic firstInitialName supplies first-match meaning and permits
duplicate spellings. New-name copy/allocation, GetToken reachability, general
READ and full evaluator/physical BIOS proofs remain separate obligations. -/
theorem intern_found_procedure_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish symbol : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (found : firstInitialName token records = some symbol)
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536) (code : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (zero : readByteReg st .bh = 0)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < (st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (tableSeparate : finish < (st.regs .sp).toNat-2) (world : BiosWorld) :
    ∃ (searchSteps : Nat) (out : State), ArchitectureCore.Steps (5+searchSteps) st out ∧
      BiosExecution (5+searchSteps) st out world world [] ∧
      InternFoundProcedurePost semantic st out scratch symbol token records finish ∧
      (∀ actual, ArchitectureCore.Steps (5+searchSteps) st actual → BiosExecution (5+searchSteps) st actual world world [] ∧
        InternFoundProcedurePost semantic st actual scratch symbol token records finish) := by
  have save := intern_save_represented_execution rep tokenRep scanRep scratchStart scratchFinish
    code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate world
  have saved := save.2.2.1
  have saveExact := intern_save_execution rep.heap code entry cs ss lower upper world
  obtain ⟨prepared,prepRun,prepBios,prepCode,prepPost,allPrep⟩ := intern_preparation_represented_execution
    saved.representation saved.tokenRep saved.scanRep saved.scratchStart saved.scratchFinish
    countBound saved.code saved.entry world
  have preparedStack : prepared.regs .sp = st.regs .sp-2 :=
    (prepPost.raw.registers .sp (by decide) (by decide)).trans saved.stack
  have originalScratch : st.regs .cx = BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [BitVec.toNat_ofNat,scratchStart]
    omega
  have preparedCx : prepared.regs .cx = st.regs .cx :=
    (prepPost.raw.registers .cx (by decide) (by decide)).trans (saved.registers .cx (by decide))
  have preparedSaved : loadWord prepared .ss (prepared.regs .sp) = BitVec.ofNat 16 scratch := by
    rw [prepPost.raw.registers .sp (by decide) (by decide)]
    exact prepPost.savedWord.trans saved.savedPointer
  have preparedCount : prepared.regs .bp = BitVec.ofNat 16 (token.length+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,prepPost.count]
    omega
  have preparedSegments : prepared.segments = st.segments := prepPost.raw.segments.trans saved.segments
  have preparedForward : prepared.flags.direction = false :=
    prepPost.raw.direction.trans ((congrArg (fun flags => flags.direction) saved.flags).trans forward)
  have preparedZero : readByteReg prepared .bh = 0 := by
    unfold readByteReg
    simp only [byteRegWord]
    rw [prepPost.raw.registers .bx (by decide) (by decide),saved.registers .bx (by decide)]
    exact zero
  obtain ⟨searchSteps,searchMachine⟩ := intern_ordered_search_uniform prepPost.tokenRep prepPost.scanRep found
    preparedSaved preparedCount countBound (by rw [preparedSegments]; exact es) preparedForward prepCode preparedZero world
  have finalPost : ∀ out : State, InternCandidateMatchedPost prepared out scratch symbol →
      InternFoundProcedurePost semantic st out scratch symbol token records finish := by
    intro out result
    have cacheState : internPreparedState semantic (internSave st) = internPreparedState semantic st := rfl
    have outRep := intern_matched_eval_memory prepPost.representation (preparedCx.trans originalScratch) result
    have outCode : RuntimeCodeLoaded out := by
      intro i inside
      simpa [result.memory,result.segments] using prepCode i inside
    have wordFrame : ∀ offset : Word, (st.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
        loadWord out .ss offset = loadWord st .ss offset := by
      intro offset above bounded
      have unchanged : loadWord out .ss offset = loadWord (internSave st) .ss offset := by
        unfold loadWord
        rw [result.memory,result.segments,prepPost.raw.memory,prepPost.raw.segments]
      exact unchanged.trans (saved.callerWords offset above bounded)
    have returned : out.ip = loadWord st .ss (st.regs .sp) := by
      rw [result.returned,preparedStack,intern_found_word_cancel]
      have unchanged : loadWord prepared .ss (st.regs .sp) = loadWord (internSave st) .ss (st.regs .sp) := by
        unfold loadWord
        rw [prepPost.raw.memory,prepPost.raw.segments]
      exact unchanged.trans (saved.callerWords (st.regs .sp) (Nat.le_refl _) upper)
    have stack : out.regs .sp = st.regs .sp+2 := by
      rw [result.stack,preparedStack]
      have four : (4 : Word) = 2+2 := by decide
      rw [four,← BitVec.add_assoc,intern_found_word_cancel]
    refine ⟨?_,outCode,result.result,intern_first_match_bound scanRep found,
      result.restored.trans originalScratch.symm,returned,stack,?_,?_,?_,
      result.segments.trans preparedSegments,
      result.direction.trans (prepPost.raw.direction.trans (congrArg (fun flags => flags.direction) saved.flags)),
      result.interrupt.trans (prepPost.raw.interrupt.trans (congrArg (fun flags => flags.interrupt) saved.flags)),
      result.trap.trans (prepPost.raw.trap.trans (congrArg (fun flags => flags.trap) saved.flags)),wordFrame⟩
    · rw [← cacheState]
      exact outRep
    · refine ⟨prepPost.tokenRep.bound,prepPost.tokenRep.nonzero,?_,?_⟩
      · intro i inside
        simpa [result.memory,result.segments] using prepPost.tokenRep.bytes i inside
      · simpa [result.memory,result.segments] using prepPost.tokenRep.terminator
    · refine ⟨prepPost.scanRep.chain,?_,?_,prepPost.scanRep.bounded⟩
      · intro offset name member
        have represented := prepPost.scanRep.names offset name member
        refine ⟨symbolName_frame represented.1 ?_,represented.2⟩
        intro i inside
        rw [result.memory,result.segments]
      · simpa [result.memory,result.segments] using prepPost.scanRep.terminal
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (result.registers reg notAx notCx notSp notSi notDi).trans
        ((prepPost.raw.registers reg notBp notDi).trans (saved.registers reg notSp))
  obtain ⟨out,searchRun,searchBios,result,allSearch⟩ := searchMachine prepared (intern_search_frame_refl prepared)
    prepPost.raw.entry prepPost.raw.candidateWord
  have prefixBios : BiosExecution 5 st prepared world world [] := by
    simpa only [List.nil_append] using bios_execution_append save.2.1 prepBios
  have fullBios : BiosExecution (5+searchSteps) st out world world [] := by
    simpa only [List.nil_append] using bios_execution_append prefixBios searchBios
  refine ⟨searchSteps,out,bios_execution_steps fullBios,fullBios,finalPost out result,?_⟩
  intro actual observed
  obtain ⟨actualPrepared,observedPrefix,observedSearch⟩ := intern_found_split (n := 5) (m := searchSteps) observed
  obtain ⟨actualSaved,observedPush,observedPrep⟩ := intern_found_split (n := 1) (m := 4) observedPrefix
  have same := saveExact.2.2.2.2.2 actualSaved observedPush
  subst actualSaved
  obtain ⟨actualPrepBios,actualPrepCode,actualPrepPost⟩ := allPrep actualPrepared observedPrep
  have shared := intern_prepared_search_frame prepPost.raw actualPrepPost.raw
  obtain ⟨_,_,_,_,allActualSearch⟩ := searchMachine actualPrepared shared actualPrepPost.raw.entry actualPrepPost.raw.candidateWord
  obtain ⟨actualSearchBios,actualResult⟩ := allActualSearch actual observedSearch
  have actualPrefixBios : BiosExecution 5 st actualPrepared world world [] := by
    simpa only [List.nil_append] using bios_execution_append save.2.1 actualPrepBios
  exact ⟨by simpa only [List.nil_append] using bios_execution_append actualPrefixBios actualSearchBios,
    finalPost actual actualResult⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_found_procedure_execution
