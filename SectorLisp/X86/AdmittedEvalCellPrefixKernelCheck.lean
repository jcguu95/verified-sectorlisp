import SectorLisp.X86.EvalQuoteObservedFirstReturn
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.EvalRuntimeApplicationDispatch

namespace SectorLisp.X86.FirmwareAdmittedEvalCellHeaderDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Generic actual cell dispatch/header; no QUOTE or
COND exclusion is assumed. Selected TEST auxiliary is for existence only. -/
private theorem readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  rw [memory]

private theorem readonly_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    RuntimeCodeLoaded out := by
  intro i bound
  simpa only [memory,segments] using code i bound

-- These seven actual instructions read memory or compare/branch; none stores.
private theorem cell_site_frame (site : EvalCellSite) (before : State) :
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).memory=before.memory ∧
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).segments=before.segments ∧
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).regs .sp=before.regs .sp := by
  cases site <;> first
    | exact ⟨rfl,rfl,rfl⟩
    | (simp only [evalCellSiteInstruction,evalCellSiteLength,RuntimeCore.execute,
        LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
       split <;> exact ⟨rfl,rfl,rfl⟩)

private theorem prepend_cpu {Protected : Address → Prop} {original before middle out : State}
    {ceiling count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (bounded : (original.regs .sp).toNat≤ceiling)
    (sp : before.regs .sp=original.regs .sp) (step : RuntimeCore.Step before middle)
    (frame : OutsideInterpreterWriteFrame before middle)
    (tail : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      count middle out world after events) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      (count+1) before out world after events := by
  have active : ¬ceiling<(before.regs .sp).toNat := by
    rw [sp]
    exact Nat.not_lt_of_ge bounded
  exact .cpu active step frame tail


/-- All seven actual TEST/JZ/JNS/XCHG/LODSW/CMP/MOV edges reach the typed
header at422. Each adjacent frame and SP guard is retained, with arbitrary
operator/arguments and no successful child or chosen machine endpoint input. -/
theorem admitted_eval_cell_header_seven_prefix {Protected : Address → Prop}
    {semantic : AssemblyLisp.EvalState} {before : State} {address ceiling : Nat}
    {function arguments : Ptr} (world : BiosWorld) (auxiliary : Bool)
    (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (function,arguments))
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before)
    (entry : before.ip=409) (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      7 before (evalCell4 (evalCellDispatch auxiliary before)) world world [] ∧
    RuntimeCore.Steps 7 before (evalCell4 (evalCellDispatch auxiliary before)) ∧
    EvalCellHeaderPost semantic (evalCellDispatch auxiliary before)
      (evalCell4 (evalCellDispatch auxiliary before)) function arguments ∧
    (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  have flags := eval_cell_test_flags auxiliary high
  have testFrame := eval_atom_test_frame auxiliary before
  have zeroFrame := eval_atom_zero_frame auxiliary before
  have dispatch := eval_cell_dispatch_steps code entry high auxiliary
  have code1 := readonly_code code testFrame.memory testFrame.segments
  have code2 := readonly_code code zeroFrame.memory zeroFrame.segments
  have code3 := readonly_code code dispatch.2.2.memory dispatch.2.2.segments
  have ip1 := eval_atom_test_ip auxiliary entry
  have ip2 : (evalAtomZero auxiliary before).ip=413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceWord : (evalCellDispatch auxiliary before).regs .ax=encodePtr (.cell address) :=
    (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep cell sourceWord
    (dispatch.2.2.direction.trans forward) code3 dispatch.2.1
  have headerIps : (evalCell1 (evalCellDispatch auxiliary before)).ip=416 ∧
      (evalCell2 (evalCellDispatch auxiliary before)).ip=417 ∧
      (evalCell3 (evalCellDispatch auxiliary before)).ip=420 := by
    eval_cell_simp
    rw [dispatch.2.1]
    decide
  have frame4 := cell_site_frame .expression (evalCellDispatch auxiliary before)
  have code4 : RuntimeCodeLoaded (evalCell1 (evalCellDispatch auxiliary before)) := readonly_code code3 frame4.1 frame4.2.1
  have frame5 := cell_site_frame .operator (evalCell1 (evalCellDispatch auxiliary before))
  have code5 : RuntimeCodeLoaded (evalCell2 (evalCellDispatch auxiliary before)) := readonly_code code4 frame5.1 frame5.2.1
  have frame6 := cell_site_frame .quoteCompare (evalCell2 (evalCellDispatch auxiliary before))
  have code6 : RuntimeCodeLoaded (evalCell3 (evalCellDispatch auxiliary before)) := readonly_code code5 frame6.1 frame6.2.1
  have frame7 := cell_site_frame .arguments (evalCell3 (evalCellDispatch auxiliary before))
  have code7 : RuntimeCodeLoaded (evalCell4 (evalCellDispatch auxiliary before)) := readonly_code code6 frame7.1 frame7.2.1
  have sp1 : (evalAtomTest auxiliary before).regs .sp=before.regs .sp :=
    congrFun testFrame.registers .sp
  have sp2 : (evalAtomZero auxiliary before).regs .sp=before.regs .sp :=
    congrFun zeroFrame.registers .sp
  have sp3 : (evalCellDispatch auxiliary before).regs .sp=before.regs .sp :=
    congrFun dispatch.2.2.registers .sp
  have sp4 : (evalCell1 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame4.2.2.trans sp3
  have sp5 : (evalCell2 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame5.2.2.trans sp4
  have sp6 : (evalCell3 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame6.2.2.trans sp5
  have sp7 : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame7.2.2.trans sp6
  have step1 : RuntimeCore.Step before (evalAtomTest auxiliary before) := ⟨auxiliary,eval_atom_site_step code .test entry auxiliary⟩
  have step2 : RuntimeCore.Step (evalAtomTest auxiliary before) (evalAtomZero auxiliary before) := ⟨false,eval_atom_site_step code1 .nilBranch ip1 false⟩
  have step3 : RuntimeCore.Step (evalAtomZero auxiliary before) (evalCellDispatch auxiliary before) := ⟨false,eval_atom_site_step code2 .symbolBranch ip2 false⟩
  have step4 : RuntimeCore.Step (evalCellDispatch auxiliary before) (evalCell1 (evalCellDispatch auxiliary before)) := ⟨false,eval_cell_site_step code3 .expression dispatch.2.1 false⟩
  have step5 : RuntimeCore.Step (evalCell1 (evalCellDispatch auxiliary before)) (evalCell2 (evalCellDispatch auxiliary before)) := ⟨false,eval_cell_site_step code4 .operator headerIps.1 false⟩
  have step6 : RuntimeCore.Step (evalCell2 (evalCellDispatch auxiliary before)) (evalCell3 (evalCellDispatch auxiliary before)) := ⟨false,eval_cell_site_step code5 .quoteCompare headerIps.2.1 false⟩
  have step7 : RuntimeCore.Step (evalCell3 (evalCellDispatch auxiliary before)) (evalCell4 (evalCellDispatch auxiliary before)) := ⟨false,eval_cell_site_step code6 .arguments headerIps.2.2 false⟩
  have tail0 : AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      0 (evalCell4 (evalCellDispatch auxiliary before))
      (evalCell4 (evalCellDispatch auxiliary before)) world world [] := .zero _ _
  have tail1 := prepend_cpu (Protected := Protected) (original := before) bounded sp6 step7
    (readonly_outside frame7.1) tail0
  have tail2 := prepend_cpu (Protected := Protected) (original := before) bounded sp5 step6
    (readonly_outside frame6.1) tail1
  have tail3 := prepend_cpu (Protected := Protected) (original := before) bounded sp4 step5
    (readonly_outside frame5.1) tail2
  have tail4 := prepend_cpu (Protected := Protected) (original := before) bounded sp3 step4
    (readonly_outside frame4.1) tail3
  have tail5 := prepend_cpu (Protected := Protected) (original := before) bounded sp2 step3
    (readonly_outside (dispatch.2.2.memory.trans zeroFrame.memory.symm)) tail4
  have tail6 := prepend_cpu (Protected := Protected) (original := before) bounded sp1 step2
    (readonly_outside (zeroFrame.memory.trans testFrame.memory.symm)) tail5
  have tail7 := prepend_cpu (Protected := Protected) (original := before) bounded rfl step1
    (readonly_outside testFrame.memory) tail6
  have runtime : RuntimeCore.Steps 7 before (evalCell4 (evalCellDispatch auxiliary before)) :=
    .succ step1 (.succ step2 (.succ step3 (.succ step4 (.succ step5 (.succ step6 (.succ step7 (.zero _)))))))
  exact ⟨tail7,runtime,header.2.1,sp7⟩

end SectorLisp.X86.FirmwareAdmittedEvalCellHeaderDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalCellHeaderDraft.admitted_eval_cell_header_seven_prefix
