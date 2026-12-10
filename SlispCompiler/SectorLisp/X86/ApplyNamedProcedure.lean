import SectorLisp.X86.ResolveDispatch
import SectorLisp.X86.ResolveAssociation

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem named_procedure_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem named_procedure_split {n m : Nat} {st out : State}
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

private theorem named_tail_frame_trans {semantic : AssemblyLisp.EvalState} {before middle out : State}
    (first : ApplyTailFrame semantic semantic before middle)
    (second : ApplyTailFrame semantic semantic middle out) : ApplyTailFrame semantic semantic before out := by
  refine ⟨second.representation,second.code,second.stack.trans first.stack,second.bx.trans first.bx,
    second.segments.trans first.segments,second.direction.trans first.direction,
    second.interrupt.trans first.interrupt,second.trap.trans first.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bounded
    have atMiddle : (middle.regs .sp).toNat ≤ offset.toNat := by rw [first.stack]; exact above
    exact (second.callerWords offset atMiddle bounded).trans (first.callerWords offset above bounded)
  · intro address old
    rfl

/-- The entire actual named-function prefix performs four dispatch instructions,
real saved-argument PUSH/CALL, finite Assoc and POP SI. Both existence and every
admitted trace reach recursive Apply334 with the original caller and arguments.
Its cost4*misses+15 is derived from a logical counted lookup, never from a desired
machine lookup result or an oracle for primitive execution. -/
theorem apply_named_entry_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {symbol : Nat} {arguments environment function : Ptr} {misses : Nat}
    (rep : EvalMemoryRep semantic st) (kind : AssemblyLisp.builtinKind symbol = .resolve)
    (lookup : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment function misses)
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol < 32768)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ∃ out : State, ArchitectureCore.Steps (4*misses+15) st out ∧
      ResolveApplyEntryPost semantic st out function arguments environment ∧
      (∀ actual, ArchitectureCore.Steps (4*misses+15) st actual →
        ResolveApplyEntryPost semantic st actual function arguments environment) := by
  have remaining : ∀ dispatch : State, ResolveDispatchPost semantic st dispatch →
      ∃ out : State, ArchitectureCore.Steps (4*misses+11) dispatch out ∧
        ResolveApplyEntryPost semantic st out function arguments environment ∧
        (∀ actual, ArchitectureCore.Steps (4*misses+11) dispatch actual →
          ResolveApplyEntryPost semantic st actual function arguments environment) := by
    intro dispatch post
    have keyBound : PtrInHeap semantic.data.next (.atom symbol) := bounded
    have dispatchLower : 516 ≤ (dispatch.regs .sp).toNat := by rw [post.frame.stack]; exact lower
    have dispatchUpper : (dispatch.regs .sp).toNat+1 < 32768 := by rw [post.frame.stack]; exact upper
    have dispatchAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
        symbol+3 < (dispatch.regs .sp).toNat-4 := by
      intro symbol car cdr found
      rw [post.frame.stack]
      exact atomicBelow symbol car cdr found
    obtain ⟨out,run,bios,lookupPost,allLookup⟩ := resolve_association_execution lookup post.frame.representation
      ((congrFun post.control.registers .ax).trans word) keyBound
      ((congrFun post.control.registers .si).trans argumentWord) argumentBound
      ((congrFun post.control.registers .dx).trans environmentWord) post.frame.code post.entry
      (post.frame.bx.trans bx) (by rw [post.frame.segments]; exact es) (post.frame.direction.trans forward)
      ((congrFun post.frame.segments .cs).trans cs) ((congrFun post.frame.segments .ss).trans ss)
      dispatchLower dispatchUpper dispatchAtomic (⟨[],[]⟩ : BiosWorld)
    have compose : ∀ actual, ResolveApplyEntryPost semantic dispatch actual function arguments environment →
        ResolveApplyEntryPost semantic st actual function arguments environment := by
      intro actual result
      exact ⟨named_tail_frame_trans post.frame result.frame,result.entry,result.functionWord,result.functionBound,
        result.argumentWord,result.argumentBound,result.environmentWord⟩
    exact ⟨out,run,compose out lookupPost,fun actual observed => compose actual (allLookup actual observed).2⟩
  obtain ⟨dispatch,dispatchRun,dispatchPost,allDispatch⟩ := resolve_dispatch_execution rep word kind bounded code entry
  obtain ⟨out,lookupRun,lookupPost,allLookup⟩ := remaining dispatch dispatchPost
  refine ⟨out,?_,lookupPost,?_⟩
  · have joined := named_procedure_append dispatchRun lookupRun
    simpa only [show 4+(4*misses+11)=4*misses+15 from by omega] using joined
  · intro actual observed
    have normalized : ArchitectureCore.Steps (4+(4*misses+11)) st actual := by
      simpa only [show 4+(4*misses+11)=4*misses+15 from by omega] using observed
    obtain ⟨actualDispatch,prefixRun,suffixRun⟩ := named_procedure_split normalized
    obtain ⟨_,_,_,allTail⟩ := remaining actualDispatch (allDispatch actualDispatch prefixRun)
    exact allTail actual suffixRun

/-- Composition case for the mutual evaluator refinement: the finite lookup
cost is extracted from the logical Assoc derivation, and a genuine recursive
Apply machine induction hypothesis discharges the re-entry at334. All admitted
prefixes use the same recursive budget and return the original caller.
This leaves the recursive Apply hypothesis explicit; it is not a complete
mutual-induction theorem or a BIOS/event-refinement theorem. -/
theorem apply_named_procedure_of_apply {effects : AssemblyLisp.PrimitiveEffects}
    {semantic output : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments environment function result : Ptr} {events : List BiosEvent} {applySteps : Nat}
    (rep : EvalMemoryRep semantic st) (kind : AssemblyLisp.builtinKind symbol = .resolve)
    (lookup : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment function)
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol < 32768)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4)
    (recursiveApply : AssemblyLisp.Apply effects semantic function arguments environment output result events)
    (applyMachine : ∀ entryState : State,
      ResolveApplyEntryPost semantic st entryState function arguments environment →
      ∃ out : State, ArchitectureCore.Steps applySteps entryState out ∧
        ApplyProcedurePost semantic output entryState out result ∧
        (∀ actual, ArchitectureCore.Steps applySteps entryState actual →
          ApplyProcedurePost semantic output entryState actual result)) :
    ∃ (misses : Nat) (out : State), ArchitectureCore.Steps ((4*misses+15)+applySteps) st out ∧
      ApplyProcedurePost semantic output st out result ∧
      AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment output result events ∧
      (∀ actual, ArchitectureCore.Steps ((4*misses+15)+applySteps) st actual →
        ApplyProcedurePost semantic output st actual result) := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics lookup
  obtain ⟨entryState,prefixRun,entryPost,allPrefix⟩ := apply_named_entry_execution rep kind counted word bounded
    argumentWord argumentBound environmentWord code entry bx es forward cs ss lower upper atomicBelow
  obtain ⟨out,applyRun,applyPost,allApply⟩ := applyMachine entryState entryPost
  refine ⟨misses,out,named_procedure_append prefixRun applyRun,
    apply_tail_apply_post_compose entryPost.frame applyPost upper,
    AssemblyLisp.Apply.resolve kind lookup recursiveApply,?_⟩
  intro actual observed
  obtain ⟨actualEntry,prefixRun,suffixRun⟩ := named_procedure_split observed
  have actualPost := allPrefix actualEntry prefixRun
  obtain ⟨_,_,_,allTail⟩ := applyMachine actualEntry actualPost
  exact apply_tail_apply_post_compose actualPost.frame (allTail actual suffixRun) upper

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_named_entry_execution
#print axioms SectorLisp.X86.apply_named_procedure_of_apply
