import SectorLisp.X86.EvalApplicationDispatch
import SectorLisp.X86.EvalApplicationFrames
import SectorLisp.X86.EvalTailFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem application_entry_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem application_entry_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixTrace,suffix⟩ := ih tail
      exact ⟨middle,.succ first prefixTrace,suffix⟩

/-- The actual application dispatch retains the original Eval return slot and
caller words. The changed AX/SI/DI are deliberately absent from this frame. -/
theorem eval_application_entry_tail_frame {semantic : AssemblyLisp.EvalState} {before middle : State}
    {function arguments : Ptr} (post : EvalApplicationEntryPost semantic before middle function arguments) :
    EvalTailFrame semantic semantic before middle := by
  refine ⟨post.representation,post.code,
    post.frame.registers .sp (by decide) (by decide) (by decide),
    post.frame.registers .dx (by decide) (by decide) (by decide),
    post.frame.registers .bx (by decide) (by decide) (by decide),
    post.frame.segments,post.frame.direction,post.frame.interrupt,post.frame.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bounded
    unfold loadWord
    rw [post.frame.memory,post.frame.segments]
  · intro address old
    rfl

/-- A genuine application continuation post at429 composes to the original
Eval409 post. Recursive Evlis, Apply and collection proofs remain obligations. -/
theorem eval_application_entry_post_compose {input output : AssemblyLisp.EvalState} {before middle out : State}
    {function arguments result : Ptr} (entryPost : EvalApplicationEntryPost input before middle function arguments)
    (continuation : EvalProcedurePost input output middle out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : EvalProcedurePost input output before out result :=
  eval_tail_post_compose (eval_application_entry_tail_frame entryPost) continuation upper

def EvalApplicationCallEntryPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments environment : Ptr) : Prop :=
  ∃ middle, EvalApplicationEntryPost semantic before middle function arguments ∧
    EvalApplicationEvlisPre semantic middle out function arguments environment

private theorem application_entry_setup {semantic : AssemblyLisp.EvalState} {before middle : State}
    {function arguments environment : Ptr}
    (post : EvalApplicationEntryPost semantic before middle function arguments)
    (environmentWord : before.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8) :
    ArchitectureCore.Steps 4 middle (evalApplicationPrep4 middle) ∧
    EvalApplicationEvlisPre semantic middle (evalApplicationPrep4 middle) function arguments environment ∧
    (∀ actual, ArchitectureCore.Steps 4 middle actual →
      EvalApplicationEvlisPre semantic middle actual function arguments environment) := by
  have stack : middle.regs .sp = before.regs .sp := post.frame.registers .sp (by decide) (by decide) (by decide)
  have environmentReg : middle.regs .dx = before.regs .dx := post.frame.registers .dx (by decide) (by decide) (by decide)
  apply eval_application_evlis_entry post.representation post.functionWord post.argumentWord
    (environmentReg.trans environmentWord) post.functionBound post.argumentBound environmentBound post.code post.entry
  · rw [post.frame.segments]
    exact cs
  · rw [post.frame.segments]
    exact ss
  · rw [stack]
    exact lower
  · rw [stack]
    exact upper
  · intro symbol car cdr found
    rw [stack]
    exact atomicBelow symbol car cdr found

/-- The real application dispatch10 and PUSH/PUSH/PUSH/CALL4 reach Evlis223.
The existential intermediate retains its own caller frame for later composition;
this theorem supplies no desired recursive result. -/
theorem eval_application_call_entry_execution {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat}
    {function arguments environment : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (function,arguments))
    (notQuote : function ≠ .atom 12) (notCond : function ≠ .atom 18)
    (expressionWord : st.regs .ax = encodePtr (.cell address))
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-8) (auxiliary : Bool) :
    ArchitectureCore.Steps 14 st (evalApplicationPrep4 (evalCondRun auxiliary st)) ∧
    EvalApplicationCallEntryPost semantic st (evalApplicationPrep4 (evalCondRun auxiliary st)) function arguments environment := by
  have dispatch := eval_application_dispatch_execution rep cell notQuote notCond expressionWord forward loaded entry auxiliary
  have setup := application_entry_setup dispatch.2.1 environmentWord environmentBound cs ss lower upper atomicBelow
  exact ⟨application_entry_append dispatch.1 setup.1,⟨evalCondRun auxiliary st,dispatch.2.1,setup.2.1⟩⟩

/-- All observed fourteen-step prefixes satisfy the same typed Evlis entry
contract, including the actual AF choice extracted from the dispatch. -/
theorem eval_application_call_entry_actual {semantic : AssemblyLisp.EvalState} {st out : State} {address : Nat}
    {function arguments environment : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (function,arguments))
    (notQuote : function ≠ .atom 12) (notCond : function ≠ .atom 18)
    (expressionWord : st.regs .ax = encodePtr (.cell address))
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-8) (actual : ArchitectureCore.Steps 14 st out) :
    EvalApplicationCallEntryPost semantic st out function arguments environment := by
  obtain ⟨middle,dispatchTrace,setupTrace⟩ := application_entry_split (n := 10) (m := 4) actual
  have dispatch := eval_application_dispatch_actual rep cell notQuote notCond expressionWord forward loaded entry dispatchTrace
  have setup := application_entry_setup dispatch environmentWord environmentBound cs ss lower upper atomicBelow
  exact ⟨middle,dispatch,setup.2.2 out setupTrace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_entry_tail_frame
#print axioms SectorLisp.X86.eval_application_entry_post_compose
#print axioms SectorLisp.X86.eval_application_call_entry_execution
#print axioms SectorLisp.X86.eval_application_call_entry_actual
