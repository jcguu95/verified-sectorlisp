import SectorLisp.X86.AdmittedEvalCellPrefixKernelCheck
import SectorLisp.X86.AdmittedQuoteHeaderKernelCheck
import SectorLisp.X86.AdmittedQuoteBranchKernelCheck
import SectorLisp.X86.AdmittedCarTailKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedRuntimeQuoteGoalDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Real generic seven-step header,
JE422 prefix1 and the already genuine CAR385/RET387 return2 produce QUOTE10.
Only an already genuine SAME return is erased forward for full post/spare
calibration. Original uniform parent and original two fetches are retained. -/
theorem admitted_runtime_eval_quote_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    AdmittedRuntimeEvalFirstReturnGoal Compatible Protected semantic semantic limit reserve
      (.cell address) environment value [] := by
  intro before parent invariant initial
  obtain ⟨headerPrefix,headerRuntime,headerPost,headerSp⟩ :=
    FirmwareAdmittedEvalCellHeaderDraft.admitted_eval_cell_header_seven_prefix
      (Protected := Protected) semantic.eval.world false parent.representation.runtime.evaluation cell
      parent.expressionWord parent.direction parent.code parent.entry (Nat.le_refl _)
  obtain ⟨representation,code,entry,zero,argumentWord,stack,spare⟩ :=
    FirmwareAdmittedQuoteHeaderResourceDraft.runtime_quote_actual_header_resources
      false parent cell argumentCell
  have bounded : ((evalCell4 (evalCellDispatch false before)).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [stack]
    exact Nat.le_refl _
  obtain ⟨branchPrefix,branchRuntime,branchCode,branchIp,branchSp,branchFrame⟩ :=
    FirmwareAdmittedQuoteBranchDraft.admitted_quote_branch_one_prefix
      (Protected := Protected) code entry zero bounded semantic.eval.world
  have carSp : (evalQuoteBranch (evalCell4 (evalCellDispatch false before))).regs .sp=before.regs .sp :=
    branchSp.trans stack
  have upper : ((evalQuoteBranch (evalCell4 (evalCellDispatch false before))).regs .sp).toNat+1<32768 := by
    rw [carSp]
    exact parent.room.upper
  have firstCar := FirmwareAdmittedCarTailDraft.car_tail_admitted_first_return
    (Protected := Protected) branchCode branchIp upper semantic.eval.world
  have sameCar : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      2 (evalQuoteBranch (evalCell4 (evalCellDispatch false before)))
      (evalQuoteRun false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [carSp,evalQuoteRun,evalQuoteTail] using firstCar
  have prefix8 := AdmittedBiosPrefix.append_prefix headerPrefix branchPrefix
  have whole : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      10 before (evalQuoteRun false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_until prefix8 sameCar
  obtain ⟨post,rep,eventSound,worldSound,cpu,bios⟩ :=
    runtime_eval_quote_observed_goal cell argumentCell before parent invariant
      10 (evalQuoteRun false before) semantic.eval.world [] (admitted_until_erases whole)
  exact ⟨10,evalQuoteRun false before,semantic.eval.world,[],whole,post,rep,rfl,rfl,cpu,bios,
    admitted_until_compatible_new transport whole initial⟩

theorem admitted_runtime_eval_quote_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    AdmittedRuntimeEvalObservedGoal Compatible Protected semantic semantic limit reserve
      (.cell address) environment value [] := by
  intro before parent invariant initial count actual after events observed
  obtain ⟨post,rep,eventSound,worldSound,cpu,bios⟩ :=
    runtime_eval_quote_observed_goal cell argumentCell before parent invariant count actual
      after events (admitted_until_erases observed)
  exact ⟨post,rep,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeQuoteGoalDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeQuoteGoalDraft.admitted_runtime_eval_quote_first_return_goal
#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeQuoteGoalDraft.admitted_runtime_eval_quote_observed_goal
