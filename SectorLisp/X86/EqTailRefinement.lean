import SectorLisp.X86.EqTailMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The real XOR/JNE/MOV-or-XOR/RET tail returns4 for equal input words and0
otherwise. AH=0 in the true path follows from the first XOR, not an assumption. -/
theorem eq_tail_word_result (firstAuxiliary lastAuxiliary : Bool) (st : State) :
    (eqTail4 firstAuxiliary lastAuxiliary st).regs .ax =
      (if st.regs .ax = st.regs .di then BitVec.ofNat 16 4 else BitVec.ofNat 16 0) := by
  by_cases same : st.regs .ax = st.regs .di
  · rw [if_pos same]
    have zero := (eq_tail_zero firstAuxiliary st).mpr same
    have firstWord : (eqTail1 firstAuxiliary st).regs .ax = 0 := by
      change (st.regs .ax ^^^ st.regs .di) = 0
      rw [same]
      simp
    have branchWord : (eqTail2 firstAuxiliary st).regs .ax = 0 := by
      unfold eqTail2
      simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
      split <;> exact firstWord
    unfold eqTail4 eqTail3
    simp only [zero,Bool.not_true,if_false]
    change BitVec.ofNat 16 (4+256*(((eqTail2 firstAuxiliary st).regs .ax).toNat/256)) = BitVec.ofNat 16 4
    rw [branchWord]
    decide
  · rw [if_neg same]
    have zero : (eqTail1 firstAuxiliary st).flags.zero = false := by
      cases flag : (eqTail1 firstAuxiliary st).flags.zero with
      | false => exact flag
      | true => exact False.elim (same ((eq_tail_zero firstAuxiliary st).mp flag))
    unfold eqTail4 eqTail3
    simp only [zero,Bool.not_false,if_true]
    change ((eqTail2 firstAuxiliary st).regs .ax ^^^ (eqTail2 firstAuxiliary st).regs .ax) = 0
    simp

/-- Actual encoded identity, rather than structural equality of Lisp values,
selects EQ. Existing verified pointer bounds exclude word truncation aliases. -/
theorem eq_tail_result {st : State} {next : Nat} {p q : Ptr} (capacity : next<8192)
    (pBound : PtrInHeap next p) (qBound : PtrInHeap next q)
    (pWord : st.regs .di = encodePtr p) (qWord : st.regs .ax = encodePtr q)
    (firstAuxiliary lastAuxiliary : Bool) :
    (eqTail4 firstAuxiliary lastAuxiliary st).regs .ax = encodePtr (AssemblyLisp.eqResult p q) := by
  rw [eq_tail_word_result,qWord,pWord,assembly_eq_machine_word capacity pBound qBound]
  by_cases same : encodePtr p = encodePtr q <;> simp_all [eq_comm]

/-- The exact four-step EQ suffix yields a real Apply procedure post, for
independent AF choices of its XOR actions and the current represented pointers. -/
theorem eq_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {p q : Ptr}
    (rep : EvalMemoryRep semantic st) (pBound : PtrInHeap semantic.data.next p) (qBound : PtrInHeap semantic.data.next q)
    (pWord : st.regs .di = encodePtr p) (qWord : st.regs .ax = encodePtr q)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 281) (firstAuxiliary lastAuxiliary : Bool) :
    ArchitectureCore.Steps 4 st (eqTail4 firstAuxiliary lastAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (eqTail4 firstAuxiliary lastAuxiliary st) (AssemblyLisp.eqResult p q) := by
  have bound : PtrInHeap semantic.data.next (AssemblyLisp.eqResult p q) := by
    unfold AssemblyLisp.eqResult
    split
    · change 4<32768
      decide
    · change 0<32768
      decide
  exact ⟨eq_tail_steps code entry firstAuxiliary lastAuxiliary,
    builtin_return_apply_post rep code (eq_tail_frame firstAuxiliary lastAuxiliary st)
      (eq_tail_result rep.heap.capacity pBound qBound pWord qWord firstAuxiliary lastAuxiliary) bound⟩

/-- Every observed actual EQ suffix has the same represented result and
caller return contract, including independently admitted XOR AF choices. -/
theorem eq_tail_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {p q : Ptr}
    (rep : EvalMemoryRep semantic st) (pBound : PtrInHeap semantic.data.next p) (qBound : PtrInHeap semantic.data.next q)
    (pWord : st.regs .di = encodePtr p) (qWord : st.regs .ax = encodePtr q)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 281) (actual : ArchitectureCore.Steps 4 st out) :
    ApplyProcedurePost semantic semantic st out (AssemblyLisp.eqResult p q) := by
  obtain ⟨firstAuxiliary,lastAuxiliary,same⟩ := eq_tail_actual code entry actual
  rw [same]
  exact (eq_tail_execution rep pBound qBound pWord qWord code entry firstAuxiliary lastAuxiliary).2

end SectorLisp.X86

#print axioms SectorLisp.X86.eq_tail_word_result
#print axioms SectorLisp.X86.eq_tail_result
#print axioms SectorLisp.X86.eq_tail_execution
#print axioms SectorLisp.X86.eq_tail_actual_post
