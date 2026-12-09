import SectorLisp.X86.EvalQuoteTail
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedQuoteBranchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. The real JE422 uses the defined CMP zero flag.
Its adjacent readonly frame supplies admission directly; no trace is lifted. -/
theorem admitted_quote_branch_one_prefix {Protected : Address → Prop}
    {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=422)
    (zero : before.flags.zero=true) (bounded : (before.regs .sp).toNat≤ceiling)
    (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      1 before (evalQuoteBranch before) world world [] ∧
    RuntimeCore.Steps 1 before (evalQuoteBranch before) ∧
    RuntimeCodeLoaded (evalQuoteBranch before) ∧ (evalQuoteBranch before).ip=385 ∧
    (evalQuoteBranch before).regs .sp=before.regs .sp ∧
    EvalReadOnly before (evalQuoteBranch before) := by
  have encodedEntry : before.ip=BitVec.ofNat 16 (evalCellSiteOffset .quoteBranch) :=
    entry.trans (by decide)
  have step : RuntimeCore.Step before (evalQuoteBranch before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalQuoteBranch] using
      eval_cell_site_step code .quoteBranch encodedEntry false⟩
  have frame := eval_quote_branch_frame before
  have outside : OutsideInterpreterWriteFrame before (evalQuoteBranch before) := by
    intro point outsidePoint
    exact congrFun frame.memory point
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun state => ceiling<(state.regs .sp).toNat) 1 before (evalQuoteBranch before) world world [] :=
    .cpu (by omega) step outside (.zero _ _)
  have finalCode : RuntimeCodeLoaded (evalQuoteBranch before) := by
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
  exact ⟨actualPrefix,.succ step (.zero _),finalCode,eval_quote_branch_ip entry zero,
    congrFun frame.registers .sp,frame⟩

end SectorLisp.X86.FirmwareAdmittedQuoteBranchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedQuoteBranchDraft.admitted_quote_branch_one_prefix
