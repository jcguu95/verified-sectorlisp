import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.EvalBaseBios
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual TEST/JZ/RET implements concrete NIL and preserves complete names
and spare RAM. Both execution and caller contract are derived for each TEST AF. -/
theorem eval_runtime_nil_spare_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {semantic : RuntimeEvalState}
    {before : State} {limit : Nat} (environment : Ptr)
    (rep : RuntimeSpareRep semantic before limit) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=409) (nil : before.regs .ax=0) (auxiliary : Bool) :
    BiosExecution 3 before (evalAtomNil auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvalProcedurePost semantic.eval semantic.eval before (evalAtomNil auxiliary before) (.atom 0) ∧
      RuntimeSpareRep semantic (evalAtomNil auxiliary before) limit ∧
      AssemblyConcrete.Eval readerContext printContext semantic (.atom 0) environment semantic (.atom 0) [] := by
  have post := eval_nil_post rep.runtime.evaluation nil auxiliary
  have outputEval := eval_memory_assoc rep.runtime.evaluation post
  exact ⟨bios_execution_base_steps (eval_nil_runtime_execution loaded entry nil auxiliary) semantic.eval.world,
    eval_readonly_procedure_post loaded post outputEval,
    runtime_spare_readonly_rep rep outputEval post.memory post.segments,
    AssemblyConcrete.Eval.nil semantic environment⟩

/-- All ten actual QUOTE instructions return the represented argument head.
The original caller contract and complete symbol/spare representation come
from the actual read-only AssocPost, without a recursive machine premise. -/
theorem eval_runtime_quote_spare_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {semantic : RuntimeEvalState}
    {before : State} {limit address : Nat} {arguments value rest environment : Ptr}
    (rep : RuntimeSpareRep semantic before limit)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest))
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=409) (auxiliary : Bool) :
    BiosExecution 10 before (evalQuoteRun auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvalProcedurePost semantic.eval semantic.eval before (evalQuoteRun auxiliary before) value ∧
      RuntimeSpareRep semantic (evalQuoteRun auxiliary before) limit ∧
      AssemblyConcrete.Eval readerContext printContext semantic (.cell address) environment semantic value [] := by
  have run := eval_quote_execution rep.runtime.evaluation cell argumentCell expressionWord forward loaded entry auxiliary
  exact ⟨bios_execution_base_steps
      (eval_quote_runtime_execution rep.runtime.evaluation cell expressionWord forward loaded entry auxiliary) semantic.eval.world,
    eval_readonly_procedure_post loaded run.2.1 run.2.2.1,
    runtime_spare_readonly_rep rep run.2.2.1 run.2.1.memory run.2.1.segments,
    AssemblyConcrete.Eval.quoted cell argumentCell⟩

/-- Actual nonzero-atom dispatch followed by the existing counted Assoc
execution implements concrete symbol lookup. The count is exactly4*misses+11;
its actual read-only frame protects all symbol records and the whole spare
suffix. There is no recursive machine IH in this evaluator base case. -/
theorem eval_runtime_symbol_spare_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {limit : Nat}
    {semantic : RuntimeEvalState} {st : State} {symbol misses : Nat} {environment result : Ptr}
    (different : symbol ≠ 0)
    (lookup : AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment result misses)
    (rep : RuntimeSpareRep semantic st limit) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (bound : PtrInHeap semantic.eval.data.next (.atom symbol)) (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (auxiliary : Bool) :
    ∃ out : State, BiosExecution (4*misses+11) st out semantic.eval.world semantic.eval.world [] ∧
      EvalProcedurePost semantic.eval semantic.eval st out result ∧
      RuntimeSpareRep semantic out limit ∧
      AssemblyConcrete.Eval readerContext printContext semantic (.atom symbol) environment semantic result [] := by
  have symbolBound : symbol < 32768 := bound
  have encodedNat : (encodePtr (.atom symbol)).toNat = symbol := by
    simp only [encodePtr,BitVec.toNat_ofNat]
    omega
  have axBound : (st.regs .ax).toNat < 32768 := by rw [keyWord,encodedNat]; exact symbolBound
  have nonzero : st.regs .ax ≠ 0 := by
    intro zero
    have equality := congrArg BitVec.toNat (keyWord.symm.trans zero)
    rw [encodedNat,show (0 : Word).toNat = 0 from by decide] at equality
    exact different equality
  have symbolTrace := eval_atom_symbol_steps loaded entry nonzero axBound auxiliary
  have frame := eval_atom_symbol_frame auxiliary st
  have prefixRep := eval_readonly_memory rep.runtime.evaluation frame
  have code : RuntimeCodeLoaded (evalAtomSymbol auxiliary st) := by
    intro i limit
    simpa [frame.memory,frame.segments] using loaded i limit
  have prefixEs : (evalAtomSymbol auxiliary st).segments .es = (evalAtomSymbol auxiliary st).segments .ds := by
    rw [frame.segments]
    exact es
  obtain ⟨out,assocRun,assocPost⟩ := assoc_count_refines lookup prefixRep.heap code symbolTrace.2 bound
    ((congrFun frame.registers .ax).trans keyWord) ((congrFun frame.registers .dx).trans environmentWord)
    ((congrFun frame.registers .bx).trans bx) prefixEs (frame.direction.trans forward)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact upper)
  have runtime := bios_execution_append
    (bios_execution_base_steps (eval_symbol_runtime_prefix loaded entry nonzero axBound auxiliary) semantic.eval.world)
    (bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift assocRun)) semantic.eval.world)
  have bios : BiosExecution (4*misses+11) st out semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append,show 3+(4*misses+8)=4*misses+11 from by omega] using runtime
  have outputRep := eval_memory_assoc prefixRep assocPost
  have post := assoc_post_transport (eval_readonly_assoc_frame frame) assocPost
  exact ⟨out,bios,eval_readonly_procedure_post loaded post outputRep,
    runtime_spare_readonly_rep rep outputRep post.memory post.segments,
    AssemblyConcrete.Eval.symbol different (AssemblyLisp.assoc_count_semantics lookup)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_nil_spare_bios
#print axioms SectorLisp.X86.eval_runtime_quote_spare_bios
#print axioms SectorLisp.X86.eval_runtime_symbol_spare_bios
