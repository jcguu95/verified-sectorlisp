import SectorLisp.X86.EvalAtomRefinement
import SectorLisp.X86.EvalProcedurePost
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem nil_world_readonly_code {before after : State}
    (loaded : RuntimeCodeLoaded before) (frame : EvalReadOnly before after) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

/-- The actual TEST/JZ/RET bytes give an ordinary CPU trace for each AF choice.
This does not infer ordinary execution from an arbitrary architecture trace. -/
theorem eval_nil_runtime_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0) (auxiliary : Bool) :
    RuntimeCore.Steps 3 st (evalAtomNil auxiliary st) := by
  have testCode := nil_world_readonly_code loaded (eval_atom_test_frame auxiliary st)
  have testIp := eval_atom_test_ip auxiliary entry
  have zero : (evalAtomTest auxiliary st).flags.zero = true :=
    (eval_atom_test_flags auxiliary st).1.mpr nil
  have retCode := nil_world_readonly_code loaded (eval_atom_zero_frame auxiliary st)
  have retIp : (evalAtomZero auxiliary st).ip = 468 := by
    rw [eval_atom_zero_ip auxiliary entry,zero]
    rfl
  exact .succ ⟨auxiliary,eval_atom_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,eval_atom_site_step testCode .nilBranch testIp false⟩
      (.succ ⟨false,eval_atom_site_step retCode .ret retIp false⟩ (.zero _)))

/-- Every admitted complete NIL execution has an empty-event BIOS-world trace
at its exact three-instruction count. Actual TEST AF is recovered from that
execution, so the world claim is not limited to a canonical witness state. -/
theorem eval_nil_actual_world {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (actual : ArchitectureCore.Steps 3 st out) (world : BiosWorld) :
    BiosExecution 3 st out world world [] := by
  obtain ⟨auxiliary,same⟩ := eval_atom_nil_actual loaded entry nil actual
  cases same
  exact bios_execution_base_steps (eval_nil_runtime_execution loaded entry nil auxiliary) world

/-- Concrete NIL conformance couples its real CPU/world execution, logical
NIL rule and complete return/frame representation. No primitive-world law,
expected output state, or desired machine result is an input. This is a base
case; other evaluator cases and actual READ/PRINT remain separate obligations. -/
theorem eval_nil_world_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} (environment : Ptr)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State,
      ArchitectureCore.Steps 3 st out ∧
      BiosExecution 3 st out semantic.world semantic.world [] ∧
      EvalProcedurePost semantic semantic st out (.atom 0) ∧
      AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) [] ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual →
        BiosExecution 3 st actual semantic.world semantic.world [] ∧
        EvalProcedurePost semantic semantic st actual (.atom 0) ∧
        AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) []) := by
  have execution := eval_nil_execution effects environment rep loaded entry nil cs ss lower upper false
  refine ⟨evalAtomNil false st,execution.1,
    bios_execution_base_steps (eval_nil_runtime_execution loaded entry nil false) semantic.world,
    eval_readonly_procedure_post loaded execution.2.2.1 execution.2.1,execution.2.2.2,?_⟩
  intro actual observed
  have refinement := eval_nil_actual_refines (effects := effects) (environment := environment)
    rep loaded entry nil observed
  exact ⟨eval_nil_actual_world loaded entry nil observed semantic.world,
    eval_readonly_procedure_post loaded refinement.2.1 refinement.1,refinement.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_nil_runtime_execution
#print axioms SectorLisp.X86.eval_nil_actual_world
#print axioms SectorLisp.X86.eval_nil_world_refines
