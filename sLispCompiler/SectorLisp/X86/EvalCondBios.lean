import SectorLisp.X86.EvalCondProcedure
import SectorLisp.X86.EvalCellRuntime
import SectorLisp.X86.BiosExecution
import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem eval_cond_bios_first_frame (st : State) : EvalReadOnly st (evalCond1 st) := by
  have genericFrame : ∀ target : Word, EvalReadOnly st (setIp st target) := by
    intro target
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact genericFrame _

private theorem eval_cond_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

private theorem eval_cond_bios_ips {st : State} (entry : st.ip = 422) (notQuote : st.flags.zero = false)
    (operatorWord : st.regs .ax = BitVec.ofNat 16 18) :
    (evalCond1 st).ip = 424 ∧ (evalCond2 st).ip = 427 ∧ (evalCond3 st).ip = 390 := by
  have firstIp : (evalCond1 st).ip = 424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have secondIp : (evalCond2 st).ip = 427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  have zero : (evalCond2 st).flags.zero = true := by
    change (((evalCond1 st).regs .ax-BitVec.ofNat 16 18) == 0) = true
    have ax : (evalCond1 st).regs .ax = st.regs .ax := by
      unfold evalCond1
      simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute]
      split <;> rfl
    rw [ax,operatorWord]
    decide
  refine ⟨firstIp,secondIp,?_⟩
  unfold evalCond3
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,zero,setIp]
  rw [secondIp]
  simp [setIp]

theorem eval_cond_tail_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 422)
    (notQuote : st.flags.zero = false) (operatorWord : st.regs .ax = BitVec.ofNat 16 18) :
    RuntimeCore.Steps 3 st (evalCond3 st) := by
  have firstMemory : (evalCond1 st).memory = st.memory := (eval_cond_bios_first_frame st).memory
  have firstSegments : (evalCond1 st).segments = st.segments := (eval_cond_bios_first_frame st).segments
  have firstCode : RuntimeCodeLoaded (evalCond1 st) := by
    intro i bound
    simpa [firstMemory,firstSegments] using loaded i bound
  have secondCode : RuntimeCodeLoaded (evalCond2 st) := firstCode
  have frame := eval_cond_tail_frame st
  have finalCode : RuntimeCodeLoaded (evalCond3 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have ips := eval_cond_bios_ips entry notQuote operatorWord
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : EvalCellSite,
      before.ip = BitVec.ofNat 16 (evalCellSiteOffset site) → RuntimeCore.Step before
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before) := by
    intro before code site ip
    exact ⟨false,eval_cell_site_step code site ip false⟩
  exact .succ (lift loaded .quoteBranch entry)
    (.succ (lift firstCode .condCompare ips.1)
      (.succ (lift secondCode .condBranch ips.2.1) (.zero _)))

/-- All ten real COND dispatch instructions are CPU-only. The semantic
fetch proves the actual operator word and branch condition, while decoded
runtime steps supply the concrete Evcon endpoint. -/
theorem eval_cond_dispatch_bios {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {clauses : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 18,clauses))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    BiosExecution 10 st (evalCondRun auxiliary st) semantic.world semantic.world [] ∧
      EvalCondEntryPost semantic st (evalCondRun auxiliary st) clauses := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  have sourceWord := (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep cell sourceWord (dispatch.2.2.direction.trans forward)
    sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax) = BitVec.ofNat 16 18 := by
    rw [sourceWord]
    exact words.2.1
  have notQuote : (evalCell4 (evalCellDispatch auxiliary st)).flags.zero = false := by
    change ((loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax)-BitVec.ofNat 16 12) == 0) = false
    rw [operatorWord]
    decide
  have runtime := eval_cond_bios_runtime_append (eval_cell_dispatch_runtime loaded entry high auxiliary)
    (eval_cond_bios_runtime_append (eval_cell_header_runtime sourceCode dispatch.2.1)
      (eval_cond_tail_runtime header.2.1.code header.2.1.entry notQuote header.2.1.functionWord))
  exact ⟨bios_execution_base_steps runtime semantic.world,
    (eval_cond_dispatch_execution rep cell expressionWord forward loaded entry auxiliary).2.1⟩

/-- Actual Eval409 COND dispatch followed by a genuine Evcon BIOS child
execution. Its finite count includes firmware, its events and worlds are
retained, and the tail frame restores the original Eval caller post. This is
one mutual-induction branch; the Evcon child obligation remains explicit. -/
theorem eval_car_first_cond_bios_of_evcon (effects : AssemblyLisp.PrimitiveEffects)
    {input output : AssemblyLisp.EvalState} {before : State}
    {address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (rep : EvalMemoryRep input before)
    (cell : AssemblyLisp.fetch input (.cell address) = some (.atom 18,clauses))
    (expressionWord : before.regs .ax = encodePtr (.cell address))
    (environmentWord : before.regs .dx = encodePtr environment)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip = 409) (upper : (before.regs .sp).toNat+1 < 32768)
    (logicalEvcon : AssemblyLisp.CarFirst.Evcon effects input clauses environment output result events)
    (evconMachine : ∀ evconEntry : State, EvalCondEntryPost input before evconEntry clauses →
      ∃ (evconSteps : Nat) (out : State),
        BiosExecution evconSteps evconEntry out input.world output.world events ∧
        EvalProcedurePost input output evconEntry out result) :
    ∃ (evconSteps : Nat) (out : State),
      BiosExecution (10+evconSteps) before out input.world output.world events ∧
      ArchitectureCore.Steps (10+evconSteps) before out ∧
      EvalProcedurePost input output before out result ∧
      AssemblyLisp.CarFirst.Eval effects input (.cell address) environment output result events := by
  have dispatch := eval_cond_dispatch_bios rep cell expressionWord forward loaded entry false
  obtain ⟨evconSteps,out,evconBios,evconPost⟩ := evconMachine (evalCondRun false before) dispatch.2
  have wholeBios : BiosExecution (10+evconSteps) before out input.world output.world events := by
    simpa only [List.nil_append] using bios_execution_append dispatch.1 evconBios
  exact ⟨evconSteps,out,wholeBios,bios_execution_steps wholeBios,
    eval_tail_post_compose (eval_cond_entry_tail_frame dispatch.2) evconPost upper,
    AssemblyLisp.CarFirst.Eval.conditional cell logicalEvcon⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_tail_runtime
#print axioms SectorLisp.X86.eval_cond_dispatch_bios
#print axioms SectorLisp.X86.eval_car_first_cond_bios_of_evcon
