import SectorLisp.X86.RuntimeQuoteFirstReturnRefinement
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedQuoteHeaderResourceDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / UNCOMPILED. Original typed QUOTE parent produces the
actual header representation, comparison flag, argument and whole spare
memory for every TEST auxiliary. No machine success or frame is assumed. -/
theorem runtime_quote_actual_header_resources
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit reserve address : Nat} {arguments value rest environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeEvalEntry semantic before limit reserve (.cell address) environment)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    EvalMemoryRep semantic.eval (evalCell4 (evalCellDispatch auxiliary before)) ∧
    RuntimeCodeLoaded (evalCell4 (evalCellDispatch auxiliary before)) ∧
    (evalCell4 (evalCellDispatch auxiliary before)).ip=422 ∧
    (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=true ∧
    (evalCell4 (evalCellDispatch auxiliary before)).regs .di=encodePtr arguments ∧
    (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp ∧
    RuntimeSpareRep semantic (evalCell4 (evalCellDispatch auxiliary before)) limit := by
  have rep := parent.representation.runtime.evaluation
  have high := eval_cell_word_high rep.heap cell parent.expressionWord
  have dispatch := eval_cell_dispatch_steps parent.code parent.entry high auxiliary
  have frame := dispatch.2.2
  have sourceRep := eval_readonly_memory rep frame
  have sourceWord := (congrFun frame.registers .ax).trans parent.expressionWord
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using parent.code index inside
  have header := eval_cell_header_execution sourceRep cell sourceWord
    (frame.direction.trans parent.direction) sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)=BitVec.ofNat 16 12 := by
    rw [sourceWord]
    exact words.2.1
  have zero := eval_cell_quote_zero operatorWord
  have stack : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (header.2.1.frame.registers .sp (by decide) (by decide) (by decide)).trans
      (congrFun frame.registers .sp)
  have memory := header.2.1.frame.memory.trans frame.memory
  have segments := header.2.1.frame.segments.trans frame.segments
  have spare := runtime_spare_readonly_rep parent.representation header.2.1.representation memory segments
  exact ⟨header.2.1.representation,header.2.1.code,header.2.1.entry,zero,
    header.2.1.argumentWord,stack,spare⟩

end SectorLisp.X86.FirmwareAdmittedQuoteHeaderResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedQuoteHeaderResourceDraft.runtime_quote_actual_header_resources
