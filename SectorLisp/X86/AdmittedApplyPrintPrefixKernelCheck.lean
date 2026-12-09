import SectorLisp.X86.AdmittedEqFirst17EdgesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.PrintBuiltinEntryBios

namespace SectorLisp.X86.FirmwareAdmittedApplyPrintPrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEqPrefixFrameDraft

/- SOURCE_ONLY / UNCOMPILED. Real2 dispatch+4header+2PRINT tail CPU prefix.
RawAX28 and arbitraryTEST auxiliary select theactual path; no CDR kind or
successfulprinter is assumed. The originalfullEntryPost is derived afterward. -/
theorem admitted_apply_print_eight_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld} {ceiling : Nat}
    {arguments first rest : Ptr}
    (rep : EvalMemoryRep semantic before) (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (word : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (auxiliary : Bool)
    (bounded : (before.regs .sp).toNat≤ceiling) (initial : Compatible before world) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      8 before (printBuiltinEntry auxiliary before) world world [] ∧
    PrintBuiltinEntryPost semantic before (printBuiltinEntry auxiliary before) first ∧
    RuntimeCore.Steps 8 before (printBuiltinEntry auxiliary before) ∧
    ArchitectureCore.Steps 8 before (printBuiltinEntry auxiliary before) ∧
    BiosExecution 8 before (printBuiltinEntry auxiliary before) world world [] ∧
    Compatible (printBuiltinEntry auxiliary before) world := by
  have next : ∀ {a b : State}, RuntimeCodeLoaded a ∧ a.regs .sp=before.regs .sp →
      EqReadonlySpFrame a b → RuntimeCodeLoaded b ∧ b.regs .sp=before.regs .sp := by
    intro a b node frame
    exact ⟨eq_readonly_sp_code node.1 frame,frame.2.2.trans node.2⟩
  have n0 : RuntimeCodeLoaded before ∧ before.regs .sp=before.regs .sp := ⟨code,rfl⟩
  have f1 := eq_apply_test_frame auxiliary before
  have n1 := next n0 f1
  have f2 := eq_apply_branch_frame auxiliary before
  have n2 := next n1 f2
  have f3 := eq_prefix_site_frame .limit false (applyDispatch auxiliary before)
  have n3 := next n2 f3
  have f4 := eq_prefix_site_frame .resolve false (builtinHeader1 (applyDispatch auxiliary before))
  have n4 := next n3 f4
  have f5 := eq_prefix_site_frame .first false (builtinHeader2 (applyDispatch auxiliary before))
  have n5 := next n4 f5
  have f6 := eq_prefix_site_frame .atomBranch false (builtinHeader3 (applyDispatch auxiliary before))
  have n6 := next n5 f6
  have f7 := eq_prefix_site_frame .printCompare false (builtinHeader4 (applyDispatch auxiliary before))
  have n7 := next n6 f7
  have f8 := eq_prefix_site_frame .printBranch false (carBranch1 (builtinHeader4 (applyDispatch auxiliary before)))
  have n8 := next n7 f8
  have dword := (congrFun (apply_dispatch_frame auxiliary before).registers .ax).trans word
  have hword := ((builtin_header_frame (applyDispatch auxiliary before)).registers .ax (by decide)).trans dword
  have dip := apply_atom_dispatch_ip (symbol := 28) word (by decide) entry auxiliary
  have hips := builtin_header_ips (symbol := 28) dword (by decide) dip
  have hip : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    simpa using hips.2.2.2
  have comparedIp : (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))).ip=262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute,setIp]
    rw [hip] <;> simp [byteAluData,setIp] <;> decide
  have s1 : RuntimeCore.Step (before) (applyTest auxiliary before) := ⟨auxiliary,apply_dispatch_site_step n0.1 .test entry auxiliary⟩
  have s2 : RuntimeCore.Step (applyTest auxiliary before) (applyDispatch auxiliary before) := ⟨auxiliary,apply_dispatch_site_step n1.1 .branch (apply_test_ip auxiliary entry) auxiliary⟩
  have s3 : RuntimeCore.Step (applyDispatch auxiliary before) (builtinHeader1 (applyDispatch auxiliary before)) := ⟨false,builtin_site_step n2.1 .limit (dip) false⟩
  have s4 : RuntimeCore.Step (builtinHeader1 (applyDispatch auxiliary before)) (builtinHeader2 (applyDispatch auxiliary before)) := ⟨false,builtin_site_step n3.1 .resolve (hips.1) false⟩
  have s5 : RuntimeCore.Step (builtinHeader2 (applyDispatch auxiliary before)) (builtinHeader3 (applyDispatch auxiliary before)) := ⟨false,builtin_site_step n4.1 .first (hips.2.1) false⟩
  have s6 : RuntimeCore.Step (builtinHeader3 (applyDispatch auxiliary before)) (builtinHeader4 (applyDispatch auxiliary before)) := ⟨false,builtin_site_step n5.1 .atomBranch (hips.2.2.1) false⟩
  have s7 : RuntimeCore.Step (builtinHeader4 (applyDispatch auxiliary before)) (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))) := ⟨false,builtin_site_step n6.1 .printCompare (hip) false⟩
  have s8 : RuntimeCore.Step (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))) (carBranch2 (builtinHeader4 (applyDispatch auxiliary before))) := ⟨false,builtin_site_step n7.1 .printBranch (comparedIp) false⟩
  have actual : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      8 before (printBuiltinEntry auxiliary before) world world [] :=
    .cpu (by omega) s1 (eq_readonly_sp_outside f1) (.cpu (by have same : (applyTest auxiliary before).regs .sp=before.regs .sp := n1.2; rw [same]; omega) s2 (eq_readonly_sp_outside f2) (.cpu (by have same : (applyDispatch auxiliary before).regs .sp=before.regs .sp := n2.2; rw [same]; omega) s3 (eq_readonly_sp_outside f3) (.cpu (by have same : (builtinHeader1 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := n3.2; rw [same]; omega) s4 (eq_readonly_sp_outside f4) (.cpu (by have same : (builtinHeader2 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := n4.2; rw [same]; omega) s5 (eq_readonly_sp_outside f5) (.cpu (by have same : (builtinHeader3 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := n5.2; rw [same]; omega) s6 (eq_readonly_sp_outside f6) (.cpu (by have same : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp := n6.2; rw [same]; omega) s7 (eq_readonly_sp_outside f7) (.cpu (by have same : (carBranch1 (builtinHeader4 (applyDispatch auxiliary before))).regs .sp=before.regs .sp := n7.2; rw [same]; omega) s8 (eq_readonly_sp_outside f8) (.zero _ _))))))))
  have runtime : RuntimeCore.Steps 8 before (printBuiltinEntry auxiliary before) :=
    .succ s1 (.succ s2 (.succ s3 (.succ s4 (.succ s5 (.succ s6 (.succ s7 (.succ s8 (.zero _))))))))
  have pure := apply_print_entry_bios rep cell word argumentsWord code entry auxiliary world
  exact ⟨actual,pure.2,runtime,ArchitectureCore.base_steps_lift runtime,pure.1,
    actual.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedApplyPrintPrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrintPrefixCurrentDraft.admitted_apply_print_eight_prefix
