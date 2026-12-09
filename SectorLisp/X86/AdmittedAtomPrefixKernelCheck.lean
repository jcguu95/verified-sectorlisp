import SectorLisp.X86.AdmittedEqFirst17EdgesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.RuntimeAtomFirstReturnRefinement

namespace SectorLisp.X86.FirmwareAdmittedAtomForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedEqPrefixFrameDraft

/-- Genuine ATOM TEST/JNS2 plus header4, retaining the original entry inputs. -/
theorem atom_prefix6_admitted {Protected : Address → Prop} {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat)
      6 before (builtinHeader4 (applyDispatch false before)) world world [] ∧
    RuntimeCodeLoaded (builtinHeader4 (applyDispatch false before)) ∧
    (builtinHeader4 (applyDispatch false before)).ip=367 ∧
    (builtinHeader4 (applyDispatch false before)).regs .sp=before.regs .sp := by
  have tag := (pure_builtin_singleton_tags symbol).1 kind
  subst symbol
  have next : ∀ {a b : State}, RuntimeCodeLoaded a ∧ a.regs .sp=before.regs .sp →
      EqReadonlySpFrame a b → RuntimeCodeLoaded b ∧ b.regs .sp=before.regs .sp := by
    intro a b node frame
    exact ⟨eq_readonly_sp_code node.1 frame,frame.2.2.trans node.2⟩
  have n0 : RuntimeCodeLoaded before ∧ before.regs .sp=before.regs .sp := ⟨code,rfl⟩
  have f1 := eq_apply_test_frame false before
  have n1 : RuntimeCodeLoaded (applyTest false before) ∧
      (applyTest false before).regs .sp=before.regs .sp := next n0 f1
  have f2 := eq_apply_branch_frame false before
  have n2 : RuntimeCodeLoaded (applyDispatch false before) ∧
      (applyDispatch false before).regs .sp=before.regs .sp := next n1 f2
  have f3 := eq_prefix_site_frame .limit false (applyDispatch false before)
  have n3 : RuntimeCodeLoaded (builtinHeader1 (applyDispatch false before)) ∧
      (builtinHeader1 (applyDispatch false before)).regs .sp=before.regs .sp := next n2 f3
  have f4 := eq_prefix_site_frame .resolve false (builtinHeader1 (applyDispatch false before))
  have n4 : RuntimeCodeLoaded (builtinHeader2 (applyDispatch false before)) ∧
      (builtinHeader2 (applyDispatch false before)).regs .sp=before.regs .sp := next n3 f4
  have f5 := eq_prefix_site_frame .first false (builtinHeader2 (applyDispatch false before))
  have n5 : RuntimeCodeLoaded (builtinHeader3 (applyDispatch false before)) ∧
      (builtinHeader3 (applyDispatch false before)).regs .sp=before.regs .sp := next n4 f5
  have f6 := eq_prefix_site_frame .atomBranch false (builtinHeader3 (applyDispatch false before))
  have n6 : RuntimeCodeLoaded (builtinHeader4 (applyDispatch false before)) ∧
      (builtinHeader4 (applyDispatch false before)).regs .sp=before.regs .sp := next n5 f6
  have dword := (congrFun (apply_dispatch_frame false before).registers .ax).trans word
  have dip := apply_atom_dispatch_ip (symbol := 50) word (by decide) entry false
  have hips := builtin_header_ips (symbol := 50) dword (by decide) dip
  have finalIp : (builtinHeader4 (applyDispatch false before)).ip=367 := by
    simpa only [if_pos (rfl : (50 : Nat)=50)] using hips.2.2.2
  have s1 : RuntimeCore.Step (before) (applyTest false before) := ⟨false,apply_dispatch_site_step n0.1 .test (entry) false⟩
  have s2 : RuntimeCore.Step (applyTest false before) (applyDispatch false before) := ⟨false,apply_dispatch_site_step n1.1 .branch (apply_test_ip false entry) false⟩
  have s3 : RuntimeCore.Step (applyDispatch false before) (builtinHeader1 (applyDispatch false before)) := ⟨false,builtin_site_step n2.1 .limit (dip) false⟩
  have s4 : RuntimeCore.Step (builtinHeader1 (applyDispatch false before)) (builtinHeader2 (applyDispatch false before)) := ⟨false,builtin_site_step n3.1 .resolve (hips.1) false⟩
  have s5 : RuntimeCore.Step (builtinHeader2 (applyDispatch false before)) (builtinHeader3 (applyDispatch false before)) := ⟨false,builtin_site_step n4.1 .first (hips.2.1) false⟩
  have s6 : RuntimeCore.Step (builtinHeader3 (applyDispatch false before)) (builtinHeader4 (applyDispatch false before)) := ⟨false,builtin_site_step n5.1 .atomBranch (hips.2.2.1) false⟩
  refine ⟨?_,n6.1,finalIp,n6.2⟩
  exact .cpu (by omega) s1 (eq_readonly_sp_outside f1) (.cpu (by rw [n1.2]; omega) s2 (eq_readonly_sp_outside f2) (.cpu (by rw [n2.2]; omega) s3 (eq_readonly_sp_outside f3) (.cpu (by rw [n3.2]; omega) s4 (eq_readonly_sp_outside f4) (.cpu (by rw [n4.2]; omega) s5 (eq_readonly_sp_outside f5) (.cpu (by rw [n5.2]; omega) s6 (eq_readonly_sp_outside f6) (.zero _ _))))))

end SectorLisp.X86.FirmwareAdmittedAtomForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAtomForwardDraft.atom_prefix6_admitted
