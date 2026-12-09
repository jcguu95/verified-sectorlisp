import SectorLisp.X86.AdmittedEqFirst17EdgesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86.FirmwareAdmittedCarPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedEqPrefixFrameDraft

/-- Genuine CAR TEST/JNS2, header4 and six comparisons/branches, retaining the original entry inputs. -/
theorem car_prefix12_admitted {Protected : Address → Prop} {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.car)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat)
      12 before (carBranch6 (builtinHeader4 (applyDispatch false before))) world world [] ∧
    RuntimeCodeLoaded (carBranch6 (builtinHeader4 (applyDispatch false before))) ∧
    (carBranch6 (builtinHeader4 (applyDispatch false before))).ip=385 ∧
    (carBranch6 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := by
  have tag := (pure_builtin_singleton_tags symbol).2 kind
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
  have f7 := eq_prefix_site_frame .printCompare false (builtinHeader4 (applyDispatch false before))
  have n7 : RuntimeCodeLoaded (carBranch1 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch1 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n6 f7
  have f8 := eq_prefix_site_frame .printBranch false (carBranch1 (builtinHeader4 (applyDispatch false before)))
  have n8 : RuntimeCodeLoaded (carBranch2 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch2 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n7 f8
  have f9 := eq_prefix_site_frame .readCompare false (carBranch2 (builtinHeader4 (applyDispatch false before)))
  have n9 : RuntimeCodeLoaded (carBranch3 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch3 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n8 f9
  have f10 := eq_prefix_site_frame .readBranch false (carBranch3 (builtinHeader4 (applyDispatch false before)))
  have n10 : RuntimeCodeLoaded (carBranch4 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch4 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n9 f10
  have f11 := eq_prefix_site_frame .carCompare false (carBranch4 (builtinHeader4 (applyDispatch false before)))
  have n11 : RuntimeCodeLoaded (carBranch5 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch5 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n10 f11
  have f12 := eq_prefix_site_frame .carBranch false (carBranch5 (builtinHeader4 (applyDispatch false before)))
  have n12 : RuntimeCodeLoaded (carBranch6 (builtinHeader4 (applyDispatch false before))) ∧
      (carBranch6 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := next n11 f12
  have dword := (congrFun (apply_dispatch_frame false before).registers .ax).trans word
  have dip := apply_atom_dispatch_ip (symbol := 34) word (by decide) entry false
  have hips := builtin_header_ips (symbol := 34) dword (by decide) dip
  have hip : (builtinHeader4 (applyDispatch false before)).ip=260 := by
    simpa using hips.2.2.2
  have hwordEncoded : (builtinHeader4 (applyDispatch false before)).regs .ax=encodePtr (.atom 34) :=
    ((builtin_header_frame (applyDispatch false before)).registers .ax (by decide)).trans dword
  have hword : (builtinHeader4 (applyDispatch false before)).regs .ax=34 := hwordEncoded.trans (by decide)
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6⟩ := car_branch_ips hword hip
  have s1 : RuntimeCore.Step (before) (applyTest false before) := ⟨false,apply_dispatch_site_step n0.1 .test (entry) false⟩
  have s2 : RuntimeCore.Step (applyTest false before) (applyDispatch false before) := ⟨false,apply_dispatch_site_step n1.1 .branch (apply_test_ip false entry) false⟩
  have s3 : RuntimeCore.Step (applyDispatch false before) (builtinHeader1 (applyDispatch false before)) := ⟨false,builtin_site_step n2.1 .limit (dip) false⟩
  have s4 : RuntimeCore.Step (builtinHeader1 (applyDispatch false before)) (builtinHeader2 (applyDispatch false before)) := ⟨false,builtin_site_step n3.1 .resolve (hips.1) false⟩
  have s5 : RuntimeCore.Step (builtinHeader2 (applyDispatch false before)) (builtinHeader3 (applyDispatch false before)) := ⟨false,builtin_site_step n4.1 .first (hips.2.1) false⟩
  have s6 : RuntimeCore.Step (builtinHeader3 (applyDispatch false before)) (builtinHeader4 (applyDispatch false before)) := ⟨false,builtin_site_step n5.1 .atomBranch (hips.2.2.1) false⟩
  have s7 : RuntimeCore.Step (builtinHeader4 (applyDispatch false before)) (carBranch1 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n6.1 .printCompare (hip) false⟩
  have s8 : RuntimeCore.Step (carBranch1 (builtinHeader4 (applyDispatch false before))) (carBranch2 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n7.1 .printBranch (ip1) false⟩
  have s9 : RuntimeCore.Step (carBranch2 (builtinHeader4 (applyDispatch false before))) (carBranch3 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n8.1 .readCompare (ip2) false⟩
  have s10 : RuntimeCore.Step (carBranch3 (builtinHeader4 (applyDispatch false before))) (carBranch4 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n9.1 .readBranch (ip3) false⟩
  have s11 : RuntimeCore.Step (carBranch4 (builtinHeader4 (applyDispatch false before))) (carBranch5 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n10.1 .carCompare (ip4) false⟩
  have s12 : RuntimeCore.Step (carBranch5 (builtinHeader4 (applyDispatch false before))) (carBranch6 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n11.1 .carBranch (ip5) false⟩
  refine ⟨?_,n12.1,ip6,n12.2⟩
  exact .cpu (by omega) s1 (eq_readonly_sp_outside f1) (.cpu (by rw [n1.2]; omega) s2 (eq_readonly_sp_outside f2) (.cpu (by rw [n2.2]; omega) s3 (eq_readonly_sp_outside f3) (.cpu (by rw [n3.2]; omega) s4 (eq_readonly_sp_outside f4) (.cpu (by rw [n4.2]; omega) s5 (eq_readonly_sp_outside f5) (.cpu (by rw [n5.2]; omega) s6 (eq_readonly_sp_outside f6) (.cpu (by rw [n6.2]; omega) s7 (eq_readonly_sp_outside f7) (.cpu (by rw [n7.2]; omega) s8 (eq_readonly_sp_outside f8) (.cpu (by rw [n8.2]; omega) s9 (eq_readonly_sp_outside f9) (.cpu (by rw [n9.2]; omega) s10 (eq_readonly_sp_outside f10) (.cpu (by rw [n10.2]; omega) s11 (eq_readonly_sp_outside f11) (.cpu (by rw [n11.2]; omega) s12 (eq_readonly_sp_outside f12) (.zero _ _))))))))))))

end SectorLisp.X86.FirmwareAdmittedCarPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCarPrefixDraft.car_prefix12_admitted
