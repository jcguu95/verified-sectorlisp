import SectorLisp.X86.InternEntryCallerPrefix
import SectorLisp.X86.InternOrderedSearchCallerReturn
import SectorLisp.X86.InternFoundProcedure

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Full existing-name Intern189 reverse correspondence for arbitrary actual
finite first-caller-return execution. Initial represented Lisp heap/token/table
and stack resources derive real saved frontier, prepared cache, first-match
atom, full heap/atomic/token/table/caller frames and unchanged BIOS world.
No selected total instruction count or successful machine post is a premise. -/
theorem intern_found_caller_return {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish symbol : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (found : firstInitialName token records=some symbol)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ offset car cdr, semantic.atomicFields offset=some (car,cdr) → offset+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (run : BiosExecutionUntil (internCallerBoundary st) count st out world after events) :
    InternFoundProcedurePost semantic st out scratch symbol token records finish ∧ world=after ∧ events=[] := by
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost⟩ := intern_entry_caller_prefix rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
  let prepared := internPreparation4 auxiliary (internSave st)
  have scratchWord : st.regs .cx=BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [scratchStart,BitVec.toNat_ofNat]
    omega
  have preparedScratch : prepared.regs .cx=BitVec.ofNat 16 scratch :=
    (preparedPost.registers .cx (by decide) (by decide) (by decide)).trans scratchWord
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  obtain ⟨matched,worldSame,eventSame⟩ := intern_ordered_search_caller_return preparedPost.tokenRep preparedPost.scanRep
    found preparedPost.saved preparedPost.counter countBound preparedEs (preparedPost.direction.trans forward)
      preparedPost.code preparedZero preparedPost.stack (intern_search_frame_refl prepared)
      preparedPost.entry preparedPost.destination tail
  have outRep := intern_matched_eval_memory preparedPost.representation preparedScratch matched
  have outCode : RuntimeCodeLoaded out := by
    unfold RuntimeCodeLoaded
    rw [matched.memory,matched.segments]
    exact preparedPost.code
  have outToken : ScratchTokenRep out scratch token := by
    refine ⟨preparedPost.tokenRep.bound,preparedPost.tokenRep.nonzero,?_,?_⟩
    · intro i inside
      rw [matched.memory,matched.segments]
      exact preparedPost.tokenRep.bytes i inside
    · rw [matched.memory,matched.segments]
      exact preparedPost.tokenRep.terminator
  have outScan : SymbolScanRep out 0 records finish := by
    refine ⟨preparedPost.scanRep.chain,?_,?_,preparedPost.scanRep.bounded⟩
    · intro offset name member
      have old := preparedPost.scanRep.names offset name member
      refine ⟨symbolName_frame old.1 ?_,old.2⟩
      intro i inside
      rw [matched.memory,matched.segments]
    · rw [matched.memory,matched.segments]
      exact preparedPost.scanRep.terminal
  have caller : loadWord prepared .ss (st.regs .sp)=loadWord st .ss (st.regs .sp) :=
    preparedPost.callerWords (st.regs .sp) (Nat.le_refl _) upper
  have returned : out.ip=loadWord st .ss (st.regs .sp) := by
    rw [matched.returned,preparedPost.stack,intern_saved_stack_pop]
    exact caller
  have outStack : out.regs .sp=st.regs .sp+2 := bios_until_stopped run
  have post : InternFoundProcedurePost semantic st out scratch symbol token records finish := by
    refine ⟨outRep,outCode,matched.result,intern_first_match_bound preparedPost.scanRep found,
      matched.restored.trans scratchWord.symm,returned,outStack,outToken,outScan,?_,
      matched.segments.trans preparedPost.segments,matched.direction.trans preparedPost.direction,
      matched.interrupt.trans preparedPost.interrupt,matched.trap.trans preparedPost.trap,?_⟩
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (matched.registers reg notAx notCx notSp notSi notDi).trans
        (preparedPost.registers reg notSp notBp notDi)
    · intro offset above bounded
      have word : loadWord out .ss offset=loadWord prepared .ss offset := by
        unfold loadWord
        rw [matched.memory,matched.segments]
      exact word.trans (preparedPost.callerWords offset above bounded)
  exact ⟨post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_found_caller_return
