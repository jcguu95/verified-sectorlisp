import SectorLisp.X86.EvalNilWorld
import SectorLisp.X86.EvalQuoteRefinement
import SectorLisp.X86.EvalCellRuntime
import SectorLisp.X86.AssocUniformBudget
import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem eval_base_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Reuse the existing NIL world theorem directly for the selected profile. -/
theorem eval_car_first_nil_bios (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} (environment : Ptr)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (nil : st.regs .ax = 0) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State, BiosExecution 3 st out semantic.world semantic.world [] ∧
      EvalProcedurePost semantic semantic st out (.atom 0) ∧
      AssemblyLisp.CarFirst.Eval effects semantic (.atom 0) environment semantic (.atom 0) [] := by
  obtain ⟨out,steps,bios,post,logical,allActual⟩ :=
    eval_nil_world_refines effects environment rep loaded entry nil cs ss lower upper
  exact ⟨out,bios,post,AssemblyLisp.CarFirst.Eval.nil semantic environment⟩

/-- Real QUOTE dispatch and CAR/RET are ordinary CPU instructions, for either
TEST AF. The typed heap fetch supplies the actual operator12 branch fact. -/
theorem eval_quote_runtime_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {arguments : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    RuntimeCore.Steps 10 st (evalQuoteRun auxiliary st) := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have frame := dispatch.2.2
  have sourceRep := eval_readonly_memory rep frame
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceWord := (congrFun frame.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep cell sourceWord
    (frame.direction.trans forward) sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax) = BitVec.ofNat 16 12 := by
    rw [sourceWord]
    exact words.2.1
  have zero := eval_cell_quote_zero operatorWord
  have branchFrame := eval_quote_branch_frame (evalCell4 (evalCellDispatch auxiliary st))
  have carCode : RuntimeCodeLoaded (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary st))) := by
    intro i bound
    simpa [branchFrame.memory,branchFrame.segments] using header.2.1.code i bound
  have branchRun : RuntimeCore.Steps 1 (evalCell4 (evalCellDispatch auxiliary st))
      (evalQuoteBranch (evalCell4 (evalCellDispatch auxiliary st))) :=
    .succ ⟨false,eval_cell_site_step header.2.1.code .quoteBranch header.2.1.entry false⟩ (.zero _)
  have carRun := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift
    (car_steps carCode (eval_quote_branch_ip header.2.1.entry zero)).1)
  exact eval_base_bios_runtime_append (eval_cell_dispatch_runtime loaded entry high auxiliary)
    (eval_base_bios_runtime_append (eval_cell_header_runtime sourceCode dispatch.2.1)
      (eval_base_bios_runtime_append branchRun carRun))

/-- Concrete QUOTE BIOS execution and original caller contract, with the
selected profile rule. No expected output machine state is an input. -/
theorem eval_car_first_quote_bios (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat}
    {arguments value rest environment : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    BiosExecution 10 st (evalQuoteRun auxiliary st) semantic.world semantic.world [] ∧
      EvalProcedurePost semantic semantic st (evalQuoteRun auxiliary st) value ∧
      AssemblyLisp.CarFirst.Eval effects semantic (.cell address) environment semantic value [] := by
  have run := eval_quote_execution rep cell argumentCell expressionWord forward loaded entry auxiliary
  exact ⟨bios_execution_base_steps (eval_quote_runtime_execution rep cell expressionWord forward loaded entry auxiliary)
      semantic.world,eval_readonly_procedure_post loaded run.2.1 run.2.2.1,
    AssemblyLisp.CarFirst.Eval.quoted cell argumentCell⟩

/-- Nonzero atom dispatch is CPU-only, for every TEST auxiliary choice. -/
theorem eval_symbol_runtime_prefix {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nonzero : st.regs .ax ≠ 0) (bound : (st.regs .ax).toNat < 32768)
    (auxiliary : Bool) : RuntimeCore.Steps 3 st (evalAtomSymbol auxiliary st) := by
  have firstFrame := eval_atom_test_frame auxiliary st
  have secondFrame := eval_atom_zero_frame auxiliary st
  have firstCode : RuntimeCodeLoaded (evalAtomTest auxiliary st) := by
    intro i limit
    simpa [firstFrame.memory,firstFrame.segments] using loaded i limit
  have secondCode : RuntimeCodeLoaded (evalAtomZero auxiliary st) := by
    intro i limit
    simpa [secondFrame.memory,secondFrame.segments] using loaded i limit
  have zeroFalse : (evalAtomTest auxiliary st).flags.zero = false := by
    cases flag : (evalAtomTest auxiliary st).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((eval_atom_test_flags auxiliary st).1.mp flag))
  have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
    rw [eval_atom_zero_ip auxiliary entry,zeroFalse]
    rfl
  exact .succ ⟨auxiliary,eval_atom_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,eval_atom_site_step firstCode .nilBranch (eval_atom_test_ip auxiliary entry) false⟩
      (.succ ⟨false,eval_atom_site_step secondCode .symbolBranch secondIp false⟩ (.zero _)))

/-- Counted Assoc already proves the real lookup instructions. Lift that
existing proof to BIOS execution and transport the unchanged-world result
through the actual symbol prefix, retaining the original Eval caller post. -/
theorem eval_car_first_symbol_bios (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol misses : Nat} {environment result : Ptr}
    (different : symbol ≠ 0)
    (lookup : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment result misses)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (bound : PtrInHeap semantic.data.next (.atom symbol)) (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (auxiliary : Bool) :
    ∃ out : State, BiosExecution (4*misses+11) st out semantic.world semantic.world [] ∧
      EvalProcedurePost semantic semantic st out result ∧
      AssemblyLisp.CarFirst.Eval effects semantic (.atom symbol) environment semantic result [] := by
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
  have prefixRep := eval_readonly_memory rep frame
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
  have runtime := eval_base_bios_runtime_append (eval_symbol_runtime_prefix loaded entry nonzero axBound auxiliary)
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift assocRun))
  have bios : BiosExecution (4*misses+11) st out semantic.world semantic.world [] := by
    simpa only [show 3+(4*misses+8)=4*misses+11 from by omega] using
      bios_execution_base_steps runtime semantic.world
  have outputRep := eval_memory_assoc prefixRep assocPost
  have post := assoc_post_transport (eval_readonly_assoc_frame frame) assocPost
  exact ⟨out,bios,eval_readonly_procedure_post loaded post outputRep,
    AssemblyLisp.CarFirst.Eval.symbol different (AssemblyLisp.assoc_count_semantics lookup)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_car_first_nil_bios
#print axioms SectorLisp.X86.eval_quote_runtime_execution
#print axioms SectorLisp.X86.eval_car_first_quote_bios
#print axioms SectorLisp.X86.eval_symbol_runtime_prefix
#print axioms SectorLisp.X86.eval_car_first_symbol_bios
