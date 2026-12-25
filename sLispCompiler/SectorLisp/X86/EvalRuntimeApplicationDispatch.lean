import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.BiosExecution
import SectorLisp.X86.EvalCellRuntime
import SectorLisp.X86.EvalApplicationDispatch

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Once QUOTE is excluded, JE422/CMP424/JE427 execute as three ordinary CPU
instructions. Their final branch may choose COND or application; the exact
semantic operator identity is checked by the separate typed dispatch theorem. -/
theorem eval_nonquote_branch_runtime {before : State} (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=422) (notQuote : before.flags.zero=false) :
    RuntimeCore.Steps 3 before (evalCond3 before) := by
  have genericFrame : ∀ target : Word, EvalReadOnly before (setIp before target) := by
    intro target
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have firstFrame : EvalReadOnly before (evalCond1 before) := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
    split <;> exact genericFrame _
  have firstCode : RuntimeCodeLoaded (evalCond1 before) := by
    intro i bound
    simpa [firstFrame.memory,firstFrame.segments] using loaded i bound
  have secondCode : RuntimeCodeLoaded (evalCond2 before) := firstCode
  have firstIp : (evalCond1 before).ip=424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have secondIp : (evalCond2 before).ip=427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  exact .succ ⟨false,eval_cell_site_step loaded .quoteBranch entry false⟩
    (.succ ⟨false,eval_cell_site_step firstCode .condCompare firstIp false⟩
      (.succ ⟨false,eval_cell_site_step secondCode .condBranch secondIp false⟩ (.zero _)))

/-- All ten actual Eval409 general-application dispatch instructions preserve
world/events and complete names/spare RAM. Bounded pointer identity excludes
QUOTE/COND; the resulting typed429 entry comes from the original actual-path
proof. TEST AF is explicit, with no desired entry representation as a premise. -/
theorem eval_runtime_application_dispatch_spare_bios {semantic : RuntimeEvalState} {before : State} {limit address : Nat}
    {function arguments : Ptr} (rep : RuntimeSpareRep semantic before limit)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (expressionWord : before.regs .ax=encodePtr (.cell address)) (forward : before.flags.direction=false)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=409) (auxiliary : Bool) :
    BiosExecution 10 before (evalCondRun auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvalApplicationEntryPost semantic.eval before (evalCondRun auxiliary before) function arguments ∧
      RuntimeSpareRep semantic (evalCondRun auxiliary before) limit := by
  have high := eval_cell_word_high rep.runtime.evaluation.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceRep := eval_readonly_memory rep.runtime.evaluation dispatch.2.2
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary before) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  have sourceWord := (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep cell sourceWord (dispatch.2.2.direction.trans forward) sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have notQuoteWord : encodePtr function≠BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective rep.runtime.evaluation.heap.capacity header.2.1.functionBound
      (show PtrInHeap semantic.eval.data.next (.atom 12) from by change 12<32768; decide)
    simpa only [encodePtr] using equal
  have quoteFlag : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12) == 0)=false
    rw [sourceWord,words.2.1]
    exact eval_subtract_beq_zero_false notQuoteWord
  have firstBios := bios_execution_base_steps (eval_cell_dispatch_runtime loaded entry high auxiliary) semantic.eval.world
  have secondBios := bios_execution_base_steps (eval_cell_header_runtime sourceCode dispatch.2.1) semantic.eval.world
  have thirdBios := bios_execution_base_steps (eval_nonquote_branch_runtime header.2.1.code header.2.1.entry quoteFlag) semantic.eval.world
  have combined := bios_execution_append firstBios (bios_execution_append secondBios thirdBios)
  have post := (eval_application_dispatch_execution rep.runtime.evaluation cell notQuote notCond expressionWord forward loaded entry auxiliary).2.1
  exact ⟨by simpa only [evalCondRun,List.nil_append,show 3+(4+3)=10 from rfl] using combined,post,
    runtime_spare_readonly_rep rep post.representation post.frame.memory post.frame.segments⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_nonquote_branch_runtime
#print axioms SectorLisp.X86.eval_runtime_application_dispatch_spare_bios
