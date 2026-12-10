import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternSearchRepresentation
import SectorLisp.X86.InternNewNameLoop

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem intern_new_procedure_split {n m : Nat} {st out : State}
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

private theorem intern_new_procedure_word_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

structure InternNewNameProcedurePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch finish : Nat) (token : List Byte) (records : List (Nat × List Byte)) : Prop where
  representation : EvalMemoryRep (internPreparedState semantic before) out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax = encodePtr (.atom finish)
  resultBound : finish < 32768
  restoredFrontier : out.regs .cx = before.regs .cx
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 (records++[(finish,token)]) (finish+token.length+1)
  firstMatch : firstInitialName token (records++[(finish,token)]) = some finish
  registers : ∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → reg ≠ .bp →
    out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- Complete actual new-name Intern189 execution: real PUSH, preparation,
finite missing-name search, REP append, POP frontier and caller RET. Every
admitted AF choice shares a derived budget and the full updated symbol-table,
heap/atomic/cache/token/caller post. The next-empty original byte and write
separation are explicit resources; no successful output or machine IH is used.
GetToken, READ, PRINT and whole evaluator closure remain separate obligations. -/
theorem intern_new_name_procedure_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (missing : firstInitialName token records = none)
    (nonempty : token ≠ [])
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536) (code : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (zero : readByteReg st .bh = 0) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (sourceEnd : scratch+token.length+1 < 65536) (destinationEnd : finish+token.length+1 < 32768)
    (codeSeparate : 471 ≤ finish) (copyTokenSeparate : finish+token.length+1 ≤ scratch)
    (copyStackSeparate : finish+token.length+1 < (st.regs .sp).toNat-2)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < finish)
    (empty : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0)
    (world : BiosWorld) :
    ∃ (searchSteps : Nat) (out : State), ArchitectureCore.Steps (8+searchSteps) st out ∧
      BiosExecution (8+searchSteps) st out world world [] ∧
      InternNewNameProcedurePost semantic st out scratch finish token records ∧
      (∀ actual, ArchitectureCore.Steps (8+searchSteps) st actual → BiosExecution (8+searchSteps) st actual world world [] ∧
        InternNewNameProcedurePost semantic st actual scratch finish token records) := by
  have save := intern_save_represented_execution rep tokenRep scanRep scratchStart scratchFinish
    code entry cs ss lower upper (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega) tokenSeparate (by omega) world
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
  have preparedStackNat : (prepared.regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [preparedStack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have preparedEmpty : prepared.memory (physical (prepared.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0 := by
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat =
        31744+finish+token.length+1 := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have byte := intern_save_byte_frame ss lower upper
      (p := physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))
      (Or.inl (by rw [point]; omega))
    rw [prepPost.raw.memory,preparedSegments]
    exact byte.trans empty
  obtain ⟨searchSteps,loopMachine⟩ := intern_new_name_loop_uniform prepPost.representation prepPost.tokenRep prepPost.scanRep
    missing nonempty (preparedCx.trans originalScratch) preparedSaved preparedCount countBound prepCode
    (by rw [preparedSegments]; exact cs) (by rw [preparedSegments]; exact ss)
    (by rw [preparedSegments]; exact es) preparedForward preparedZero sourceEnd destinationEnd codeSeparate copyTokenSeparate
    (by rw [preparedStackNat]; omega) (by rw [preparedStackNat]; omega) fields preparedEmpty world
  have finalPost : ∀ out : State,
      InternNewNamePost (internPreparedState semantic (internSave st)) prepared out scratch finish token records →
      InternNewNameProcedurePost semantic st out scratch finish token records := by
    intro out result
    have cacheState : internPreparedState semantic (internSave st) = internPreparedState semantic st := rfl
    have returned : out.ip = loadWord st .ss (st.regs .sp) := by
      rw [result.returned,preparedStack,intern_new_procedure_word_cancel]
      have unchanged : loadWord prepared .ss (st.regs .sp) = loadWord (internSave st) .ss (st.regs .sp) := by
        unfold loadWord
        rw [prepPost.raw.memory,prepPost.raw.segments]
      exact unchanged.trans (saved.callerWords (st.regs .sp) (Nat.le_refl _) upper)
    have stack : out.regs .sp = st.regs .sp+2 := by
      rw [result.stack,preparedStack]
      have four : (4 : Word) = 2+2 := by decide
      rw [four,← BitVec.add_assoc,intern_new_procedure_word_cancel]
    refine ⟨?_,result.code,result.result,result.resultBound,result.restored.trans preparedCx,returned,stack,
      result.tokenRep,result.scanRep,result.firstMatch,?_,result.segments.trans preparedSegments,
      result.direction.trans (prepPost.raw.direction.trans (congrArg (fun flags => flags.direction) saved.flags)),
      result.interrupt.trans (prepPost.raw.interrupt.trans (congrArg (fun flags => flags.interrupt) saved.flags)),
      result.trap.trans (prepPost.raw.trap.trans (congrArg (fun flags => flags.trap) saved.flags)),?_⟩
    · rw [← cacheState]
      exact result.representation
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (result.registers reg notAx notCx notSp notSi notDi).trans
        ((prepPost.raw.registers reg notBp notDi).trans (saved.registers reg notSp))
    · intro offset above bounded
      have preparedAbove : (prepared.regs .sp).toNat ≤ offset.toNat := by rw [preparedStackNat]; omega
      have unchanged : loadWord prepared .ss offset = loadWord (internSave st) .ss offset := by
        unfold loadWord
        rw [prepPost.raw.memory,prepPost.raw.segments]
      exact (result.callerWords offset preparedAbove bounded).trans (unchanged.trans (saved.callerWords offset above bounded))
  obtain ⟨out,loopRun,loopBios,result,allLoop⟩ := loopMachine prepared (intern_search_frame_refl prepared)
    prepPost.raw.entry prepPost.raw.candidateWord
  have prefixBios : BiosExecution 5 st prepared world world [] := by
    simpa only [List.nil_append] using bios_execution_append save.2.1 prepBios
  have fullBios : BiosExecution (8+searchSteps) st out world world [] := by
    simpa [List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bios_execution_append prefixBios loopBios
  refine ⟨searchSteps,out,bios_execution_steps fullBios,fullBios,finalPost out result,?_⟩
  intro actual observed
  have normalized : ArchitectureCore.Steps (5+(searchSteps+3)) st actual := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using observed
  obtain ⟨actualPrepared,observedPrefix,observedLoop⟩ := intern_new_procedure_split (n := 5) (m := searchSteps+3) normalized
  obtain ⟨actualSaved,observedPush,observedPrep⟩ := intern_new_procedure_split (n := 1) (m := 4) observedPrefix
  have same := saveExact.2.2.2.2.2 actualSaved observedPush
  subst actualSaved
  obtain ⟨actualPrepBios,actualPrepCode,actualPrepPost⟩ := allPrep actualPrepared observedPrep
  have shared := intern_prepared_search_frame prepPost.raw actualPrepPost.raw
  obtain ⟨_,_,_,_,allActualLoop⟩ := loopMachine actualPrepared shared actualPrepPost.raw.entry actualPrepPost.raw.candidateWord
  obtain ⟨actualLoopBios,actualResult⟩ := allActualLoop actual observedLoop
  have actualPrefixBios : BiosExecution 5 st actualPrepared world world [] := by
    simpa only [List.nil_append] using bios_execution_append save.2.1 actualPrepBios
  exact ⟨by simpa [List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    bios_execution_append actualPrefixBios actualLoopBios,finalPost actual actualResult⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_new_name_procedure_execution
