import SectorLisp.X86.EvconSelected
import SectorLisp.X86.EvconSkip

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem branches_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- Bounded encoding makes a non-NIL semantic predicate a nonzero machine
word. Undefined TEST AF is not involved in that pointer-identity argument. -/
theorem evcon_non_nil_word {next : Nat} {predicate : Ptr} {word : Word}
    (capacity : next < 8192) (bound : PtrInHeap next predicate)
    (encoded : word = encodePtr predicate) (nonNil : predicate ≠ .atom 0) : word ≠ 0 := by
  intro zero
  apply nonNil
  apply encodePtr_injective capacity bound (show PtrInHeap next (.atom 0) from by change (0 : Nat) < 32768; decide)
  rw [show (0 : Word) = BitVec.ofNat 16 0 from by decide] at zero
  simpa only [encodePtr] using encoded.symm.trans zero

def EvconBodyContinuationPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (currentClause bodyTail body : Ptr) : Prop :=
  ∃ middle : State, EvconReturnFrame before middle ∧
    EvconSelectedPost semantic middle out currentClause bodyTail body

/-- The actual semantic predicate pointer selects the nonzero path. Current
heap fetches, the actual saved clauses word, and source stack/atomic bounds
supply every contract for the seven real instructions through body Eval409. -/
theorem evcon_body_after_predicate {semantic : AssemblyLisp.EvalState} {st : State}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    (rep : EvalMemoryRep semantic st)
    (predicateWord : st.regs .ax = encodePtr predicate) (predicateBound : PtrInHeap semantic.data.next predicate)
    (nonNil : predicate ≠ .atom 0)
    (savedClauses : loadWord st .ss (st.regs .sp) = encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic clauses = some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic currentClause = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic bodyTail = some (body,rest))
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat) :
    ∃ out : State, ArchitectureCore.Steps 7 st out ∧
      EvconBodyContinuationPost semantic st out currentClause bodyTail body ∧
      (∀ actual, ArchitectureCore.Steps 7 st actual →
        EvconBodyContinuationPost semantic st actual currentClause bodyTail body) := by
  have nonzero := evcon_non_nil_word rep.heap.capacity predicateBound predicateWord nonNil
  have continueRun : ∀ auxiliary : Bool,
      ArchitectureCore.Steps 4 (evconReturnDispatch auxiliary st)
        (evconSelectedBody (evconReturnDispatch auxiliary st)) ∧
      EvconSelectedPost semantic (evconReturnDispatch auxiliary st)
        (evconSelectedBody (evconReturnDispatch auxiliary st)) currentClause bodyTail body ∧
      (∀ actual, ArchitectureCore.Steps 4 (evconReturnDispatch auxiliary st) actual →
        EvconSelectedPost semantic (evconReturnDispatch auxiliary st) actual currentClause bodyTail body) := by
    intro auxiliary
    have frame := evcon_return_frame auxiliary st
    have nextRep := evcon_return_eval_memory rep auxiliary
    have nextCode : RuntimeCodeLoaded (evconReturnDispatch auxiliary st) := by
      intro i bound
      simpa [frame.memory,frame.segments] using loaded i bound
    have nextEntry : (evconReturnDispatch auxiliary st).ip = 402 := by
      change (evconReturnDispatch auxiliary st).ip = BitVec.ofNat 16 402
      simpa only [if_neg nonzero] using evcon_return_ip entry auxiliary
    have nextStack : ((evconReturnDispatch auxiliary st).regs .sp).toNat = (st.regs .sp).toNat+2 := by
      rw [frame.stack]
      simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 from by decide]
      omega
    have nextLower : 514 ≤ ((evconReturnDispatch auxiliary st).regs .sp).toNat := by rw [nextStack]; omega
    have nextUpper : ((evconReturnDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [nextStack]; omega
    have nextAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
        symbol+3 < ((evconReturnDispatch auxiliary st).regs .sp).toNat-2 := by
      intro symbol car cdr found
      rw [nextStack]
      have below := atomicBelow symbol car cdr found
      omega
    exact evcon_selected_execution nextRep clausesCell tailCell bodyCell (frame.clauses.trans savedClauses)
      nextCode nextEntry ((frame.registers .bx (by decide) (by decide)).trans bx)
      ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      nextLower nextUpper nextAtomic
  have bodyRun := continueRun false
  refine ⟨evconSelectedBody (evconReturnDispatch false st),
    branches_append (evcon_return_steps loaded entry false) bodyRun.1,
    ⟨evconReturnDispatch false st,evcon_return_frame false st,bodyRun.2.1⟩,?_⟩
  intro actual observed
  obtain ⟨middle,first,suffix⟩ := pairlis_architecture_split (n := 3) (m := 4) observed
  obtain ⟨auxiliary,equal⟩ := evcon_return_actual loaded entry first
  subst middle
  exact ⟨evconReturnDispatch auxiliary st,evcon_return_frame auxiliary st,(continueRun auxiliary).2.2 actual suffix⟩

/-- At body Eval entry the saved clauses slot has been consumed, so SP is the
predicate-return SP plus2. Environment/cache/heap meanings remain current. -/
theorem evcon_body_continuation_contract {semantic : AssemblyLisp.EvalState} {before out : State}
    {currentClause bodyTail body : Ptr}
    (post : EvconBodyContinuationPost semantic before out currentClause bodyTail body) :
    EvalMemoryRep semantic out ∧ RuntimeCodeLoaded out ∧ out.ip = 409 ∧
    out.regs .ax = encodePtr body ∧ PtrInHeap semantic.data.next body ∧
    out.regs .sp = before.regs .sp+2 ∧ out.regs .dx = before.regs .dx ∧
    out.regs .bx = before.regs .bx ∧ out.segments = before.segments ∧
    out.flags.direction = before.flags.direction ∧ out.flags.interrupt = before.flags.interrupt ∧
    out.flags.trap = before.flags.trap := by
  obtain ⟨middle,sourcePrefix,bodyPost⟩ := post
  exact ⟨bodyPost.representation,bodyPost.code,bodyPost.entry,bodyPost.body,bodyPost.bodyBound,
    bodyPost.stack.trans sourcePrefix.stack,
    bodyPost.environment.trans (sourcePrefix.registers .dx (by decide) (by decide)),
    bodyPost.bx.trans (sourcePrefix.registers .bx (by decide) (by decide)),
    bodyPost.segments.trans sourcePrefix.segments,
    (congrArg (fun flags => flags.direction) bodyPost.flags).trans sourcePrefix.direction,
    (congrArg (fun flags => flags.interrupt) bodyPost.flags).trans sourcePrefix.interrupt,
    (congrArg (fun flags => flags.trap) bodyPost.flags).trans sourcePrefix.trap⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_non_nil_word
#print axioms SectorLisp.X86.evcon_body_after_predicate
#print axioms SectorLisp.X86.evcon_body_continuation_contract
