import SectorLisp.X86.EvalProcedurePost
import SectorLisp.X86.EvalAtomRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Complete actual NIL runs realize the common Eval post for every admitted
TEST AF choice, including the original return word and all caller words. -/
theorem eval_nil_procedure_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} (environment : Ptr)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State, ArchitectureCore.Steps 3 st out ∧ EvalProcedurePost semantic semantic st out (.atom 0) ∧
      AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) [] ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → EvalProcedurePost semantic semantic st actual (.atom 0) ∧
        AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) []) := by
  have execution := eval_nil_execution effects environment rep loaded entry nil cs ss lower upper false
  refine ⟨evalAtomNil false st,execution.1,
    eval_readonly_procedure_post loaded execution.2.2.1 execution.2.1,execution.2.2.2,?_⟩
  intro actual observed
  have refinement := eval_nil_actual_refines (effects := effects) (environment := environment)
    rep loaded entry nil observed
  exact ⟨eval_readonly_procedure_post loaded refinement.2.1 refinement.1,refinement.2.2⟩

/-- Each actual TEST variant has a finite symbol run with the common Eval
return/frame post. This does not assert a common full cost across variants. -/
theorem eval_symbol_procedure_execution (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {environment result : Ptr}
    (different : symbol ≠ 0) (run : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment result)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∀ auxiliary, ∃ (out : State) (count : Nat), ArchitectureCore.Steps (3+count) st out ∧
      EvalProcedurePost semantic semantic st out result ∧
      AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result [] := by
  intro auxiliary
  obtain ⟨out,count,trace,repOut,post,semantics⟩ := eval_symbol_execution effects different run rep loaded entry
    bound keyWord environmentWord bx es forward cs ss stackLower stackUpper auxiliary
  exact ⟨out,count,trace,eval_readonly_procedure_post loaded post repOut,semantics⟩

/-- The common post covers every actual suffix of an observed symbol prefix
at its proven finite cost. AF-variant cost uniformity remains a separate claim. -/
theorem eval_symbol_prefix_procedure_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st middle : State}
    {symbol : Nat} {environment result : Ptr}
    (different : symbol ≠ 0)
    (run : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment result)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768)
    (observedPrefix : ArchitectureCore.Steps 3 st middle) :
    ∃ count : Nat,
      (∃ out : State, ArchitectureCore.Steps count middle out) ∧
      (∀ out : State, ArchitectureCore.Steps count middle out →
        ArchitectureCore.Steps (3+count) st out ∧ EvalProcedurePost semantic semantic st out result ∧
        AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result []) := by
  obtain ⟨count,witness,allActual⟩ := eval_symbol_observed_prefix_refines effects different run rep loaded entry
    bound keyWord environmentWord bx es forward cs ss stackLower stackUpper observedPrefix
  refine ⟨count,witness,?_⟩
  intro out observedSuffix
  obtain ⟨trace,repOut,post,semantics⟩ := allActual out observedSuffix
  exact ⟨trace,eval_readonly_procedure_post loaded post repOut,semantics⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_nil_procedure_refines
#print axioms SectorLisp.X86.eval_symbol_procedure_execution
#print axioms SectorLisp.X86.eval_symbol_prefix_procedure_refines
