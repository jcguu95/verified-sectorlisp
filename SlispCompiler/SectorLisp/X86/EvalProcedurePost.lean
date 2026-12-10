import SectorLisp.X86.EvalQuoteRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- A target contract for the recursive Eval proof. This definition alone
asserts no machine refinement. Output atomic view, raw BP cache and BIOS world
are those of the actual output semantics, rather than forced to input values. -/
structure EvalProcedurePost (input output : AssemblyLisp.EvalState) (before out : State) (result : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax = encodePtr result
  resultBound : PtrInHeap output.data.next result
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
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

/-- Existing read-only procedure proofs supply the common recursive post,
including every original caller word and exact old-heap agreement. -/
theorem eval_readonly_procedure_post {semantic : AssemblyLisp.EvalState} {before out : State} {result : Ptr}
    (loaded : RuntimeCodeLoaded before)
    (post : AssocPost before out semantic.data.heap semantic.data.next result)
    (rep : EvalMemoryRep semantic out) : EvalProcedurePost semantic semantic before out result := by
  have code : RuntimeCodeLoaded out := by
    intro i bound
    simpa [post.memory,post.segments] using loaded i bound
  refine ⟨rep,code,post.resultWord,post.resultBound,post.returned,post.stack,
    post.registers .dx (by decide) (by decide) (by decide) (by decide),
    post.registers .bx (by decide) (by decide) (by decide) (by decide),post.segments,
    post.direction,post.interrupt,post.trap,?_,Nat.le_refl _,?_⟩
  · intro offset _ _
    unfold loadWord
    rw [post.memory,post.segments]
  · intro address _
    rfl

/-- Input environment pointer bounds survive the common Eval contract without
changing its encoded identity or assuming a copied environment pointer. -/
theorem eval_procedure_environment {input output : AssemblyLisp.EvalState} {before out : State}
    {result environment : Ptr} (post : EvalProcedurePost input output before out result)
    (word : before.regs .dx = encodePtr environment) (bound : PtrInHeap input.data.next environment) :
    out.regs .dx = encodePtr environment ∧ PtrInHeap output.data.next environment :=
  ⟨post.environment.trans word,ptrInHeap_mono post.heapOrder bound⟩

/-- The complete actual QUOTE path already realizes the common Eval target
contract. This proves a concrete base case; other recursive cases remain open. -/
theorem eval_quote_procedure_refines {effects : AssemblyLisp.PrimitiveEffects}
    {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat} {arguments value rest environment : Ptr}
    (rep : EvalMemoryRep semantic st)
    (expressionCell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) :
    ∃ out : State, ArchitectureCore.Steps 10 st out ∧ EvalProcedurePost semantic semantic st out value ∧
      AssemblyLisp.Eval effects semantic (.cell address) environment semantic value [] ∧
      (∀ actual, ArchitectureCore.Steps 10 st actual → EvalProcedurePost semantic semantic st actual value ∧
        AssemblyLisp.Eval effects semantic (.cell address) environment semantic value []) := by
  obtain ⟨out,trace,post,memory,semantics,allActual⟩ :=
    eval_quote_refines rep expressionCell argumentCell expressionWord forward loaded entry
  refine ⟨out,trace,eval_readonly_procedure_post loaded post memory,semantics,?_⟩
  intro actual observed
  have refined := allActual actual observed
  exact ⟨eval_readonly_procedure_post loaded refined.1 refined.2.1,refined.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_readonly_procedure_post
#print axioms SectorLisp.X86.eval_procedure_environment
#print axioms SectorLisp.X86.eval_quote_procedure_refines
