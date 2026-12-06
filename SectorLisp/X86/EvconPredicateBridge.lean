import SectorLisp.X86.EvalProcedurePost
import SectorLisp.X86.EvconBranches

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem predicate_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Both bytes of every original caller word survive the real predicate CALL
setup, independently of its value or the future callee behavior. -/
theorem evcon_prep_caller_word {st : State} (entry : st.ip = 390) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (evconPrep4 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := evcon_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := evcon_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(evcon_prep_frame st).2.2.2.2.2.2.1,first,second]

structure EvconPredicateReturnPost (input output : AssemblyLisp.EvalState) (before out : State)
    (clauses predicate : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  entry : out.ip = 397
  result : out.regs .ax = encodePtr predicate
  resultBound : PtrInHeap output.data.next predicate
  savedClauses : loadWord out .ss (out.regs .sp) = encodePtr clauses
  stack : out.regs .sp = before.regs .sp-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ output.data.next
  oldHeap : OldAgree input.data.heap output.data.heap input.data.next

/-- Conditional composition for the eventual recursive Eval induction. A
proved common callee post and actual setup post imply the real predicate return
entry, preserving the original clauses word through the caller-word frame.
This lemma alone does not assert that predicate Eval realizes its post. -/
theorem evcon_predicate_return_bridge {input output : AssemblyLisp.EvalState} {before out : State}
    {clauses test predicate : Ptr}
    (setup : EvconPredicatePre input before (evconPrep4 before) clauses test)
    (callee : EvalProcedurePost input output (evconPrep4 before) out predicate)
    (entry : before.ip = 390) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    EvconPredicateReturnPost input output before out clauses predicate := by
  have firstNat : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondNat : (before.regs .sp-2-2).toNat = (before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
  have calledNat : ((evconPrep4 before).regs .sp).toNat = (before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat]
    omega
  have stack : out.regs .sp = before.regs .sp-2 := by
    rw [callee.stack,setup.stack]
    exact predicate_sub_add _ _
  have saved : loadWord out .ss (out.regs .sp) = encodePtr clauses := by
    rw [stack]
    have frame := callee.callerWords (before.regs .sp-2)
      (by rw [calledNat,firstNat]; omega) (by rw [firstNat]; omega)
    exact frame.trans setup.savedClauses
  refine ⟨callee.representation,callee.code,callee.returned.trans setup.returnWord,callee.resultWord,
    callee.resultBound,saved,stack,callee.environment.trans setup.environment,callee.bx.trans setup.bx,
    callee.segments.trans setup.segments,?_,?_,?_,?_,callee.heapOrder,callee.oldHeap⟩
  · exact callee.direction.trans (congrArg (fun flags => flags.direction) setup.flags)
  · exact callee.interrupt.trans (congrArg (fun flags => flags.interrupt) setup.flags)
  · exact callee.trap.trans (congrArg (fun flags => flags.trap) setup.flags)
  · intro offset above bounded
    have calledAbove : ((evconPrep4 before).regs .sp).toNat ≤ offset.toNat := by rw [calledNat]; omega
    exact (callee.callerWords offset calledAbove bounded).trans
      (evcon_prep_caller_word entry ss lower upper above bounded)

/-- A derived NIL predicate return feeds all four actual skip instructions.
The current semantic CDR, not the old clause-list tail, supplies the next entry.
The common callee post is still a recursive-induction obligation. -/
theorem evcon_predicate_nil_skip {input output : AssemblyLisp.EvalState} {before returned : State}
    {clauses test ignored tail : Ptr}
    (setup : EvconPredicatePre input before (evconPrep4 before) clauses test)
    (callee : EvalProcedurePost input output (evconPrep4 before) returned (.atom 0))
    (current : AssemblyLisp.fetch output clauses = some (ignored,tail))
    (entry : before.ip = 390) (bx : before.regs .bx = 2) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    ∃ out : State, ArchitectureCore.Steps 4 returned out ∧ EvconSkipPost output returned out tail ∧
      (∀ actual, ArchitectureCore.Steps 4 returned actual → EvconSkipPost output returned actual tail) := by
  have post := evcon_predicate_return_bridge setup callee entry ss lower upper
  have nil : returned.regs .ax = 0 := by
    change returned.regs .ax = BitVec.ofNat 16 0
    simpa only [encodePtr] using post.result
  have run := evcon_skip_entry post.representation current post.savedClauses nil post.code post.entry
    (post.bx.trans bx) false
  exact ⟨evconSkipped false returned,run.1,run.2.1,
    fun actual observed => evcon_skip_actual post.representation current post.savedClauses nil post.code post.entry
      (post.bx.trans bx) observed⟩

/-- The same conditional callee composition feeds the complete seven-step
selected-body continuation. Output atomic bounds are explicit resource proof
obligations; the predicate machine result is not inferred from semantics alone. -/
theorem evcon_predicate_selected_body {input output : AssemblyLisp.EvalState} {before returned : State}
    {clauses test predicate currentClause currentRest ignored bodyTail body rest : Ptr}
    (setup : EvconPredicatePre input before (evconPrep4 before) clauses test)
    (callee : EvalProcedurePost input output (evconPrep4 before) returned predicate)
    (nonNil : predicate ≠ .atom 0)
    (currentClauses : AssemblyLisp.fetch output clauses = some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch output currentClause = some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch output bodyTail = some (body,rest))
    (entry : before.ip = 390) (bx : before.regs .bx = 2)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (outputAtomicBelow : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-2) :
    ∃ out : State, ArchitectureCore.Steps 7 returned out ∧
      EvconBodyContinuationPost output returned out currentClause bodyTail body ∧
      (∀ actual, ArchitectureCore.Steps 7 returned actual →
        EvconBodyContinuationPost output returned actual currentClause bodyTail body) := by
  have post := evcon_predicate_return_bridge setup callee entry ss lower upper
  have stackNat : (returned.regs .sp).toNat = (before.regs .sp).toNat-2 := by
    rw [post.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have returnedLower : 512 ≤ (returned.regs .sp).toNat := by rw [stackNat]; omega
  have returnedUpper : (returned.regs .sp).toNat+3 < 32768 := by rw [stackNat]; omega
  have returnedAtomic : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (returned.regs .sp).toNat := by rw [stackNat]; exact outputAtomicBelow
  exact evcon_body_after_predicate post.representation post.result post.resultBound nonNil post.savedClauses
    currentClauses currentTail currentBody post.code post.entry (post.bx.trans bx)
    ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    returnedLower returnedUpper returnedAtomic

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_prep_caller_word
#print axioms SectorLisp.X86.evcon_predicate_return_bridge
#print axioms SectorLisp.X86.evcon_predicate_nil_skip

#print axioms SectorLisp.X86.evcon_predicate_selected_body
