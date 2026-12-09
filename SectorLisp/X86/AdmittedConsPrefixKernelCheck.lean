import SectorLisp.X86.BinaryBuiltinObserved
import SectorLisp.X86.AdmittedEqFirst17EdgesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.RuntimeUniformConsBios

namespace SectorLisp.X86.FirmwareAdmittedConsPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEqPrefixFrameDraft

/-- Actual TEST/JNS2, header4, comparisons8 and argument3; no admitted
    execution or callee completion occurs among its inputs. -/
theorem cons_prefix17_admitted {Protected : Address → Prop} {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cons)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat)
      17 before (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))) world world [] ∧
    RuntimeCodeLoaded (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))) ∧
    (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))).ip=240 ∧
    (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have notAtom : symbol ≠ 50 := by omega
  have sameTag : symbol = 42 := by
    by_cases equal : symbol = 42
    · exact equal
    · have eqKind : AssemblyLisp.builtinKind symbol = .eq :=
        (AssemblyLisp.builtin_dispatch_cases symbol).2.mpr ⟨by omega,upper⟩
      rw [eqKind] at kind
      cases kind
  have next : ∀ {a b : State}, RuntimeCodeLoaded a ∧ a.regs .sp=before.regs .sp →
      EqReadonlySpFrame a b → RuntimeCodeLoaded b ∧ b.regs .sp=before.regs .sp := by
    intro a b node frame
    exact ⟨eq_readonly_sp_code node.1 frame,frame.2.2.trans node.2⟩
  have n0 : RuntimeCodeLoaded before ∧ before.regs .sp=before.regs .sp := ⟨code,rfl⟩
  have f1 := eq_apply_test_frame false before
  have n1 := next n0 f1
  have f2 := eq_apply_branch_frame false before
  have n2 := next n1 f2
  have f3 := eq_prefix_site_frame .limit false (applyDispatch false before)
  have n3 := next n2 f3
  have f4 := eq_prefix_site_frame .resolve false (builtinHeader1 (applyDispatch false before))
  have n4 := next n3 f4
  have f5 := eq_prefix_site_frame .first false (builtinHeader2 (applyDispatch false before))
  have n5 := next n4 f5
  have f6 := eq_prefix_site_frame .atomBranch false (builtinHeader3 (applyDispatch false before))
  have n6 := next n5 f6
  have f7 := eq_prefix_site_frame .printCompare false (builtinHeader4 (applyDispatch false before))
  have n7 := next n6 f7
  have f8 := eq_prefix_site_frame .printBranch false (cdrBranch1 (builtinHeader4 (applyDispatch false before)))
  have n8 := next n7 f8
  have f9 := eq_prefix_site_frame .readCompare false (cdrBranch2 (builtinHeader4 (applyDispatch false before)))
  have n9 := next n8 f9
  have f10 := eq_prefix_site_frame .readBranch false (cdrBranch3 (builtinHeader4 (applyDispatch false before)))
  have n10 := next n9 f10
  have f11 := eq_prefix_site_frame .carCompare false (cdrBranch4 (builtinHeader4 (applyDispatch false before)))
  have n11 := next n10 f11
  have f12 := eq_prefix_site_frame .carBranch false (cdrBranch5 (builtinHeader4 (applyDispatch false before)))
  have n12 := next n11 f12
  have f13 := eq_prefix_site_frame .consCompare false (cdrBranch6 (builtinHeader4 (applyDispatch false before)))
  have n13 := next n12 f13
  have f14 := eq_prefix_site_frame .cdrBranch false (cdrBranch7 (builtinHeader4 (applyDispatch false before)))
  have n14 := next n13 f14
  have f15 := eq_prefix_site_frame .tail false (cdrBranch8 (builtinHeader4 (applyDispatch false before)))
  have n15 := next n14 f15
  have f16 := eq_prefix_site_frame .second false (binaryArgs1 (cdrBranch8 (builtinHeader4 (applyDispatch false before))))
  have n16 := next n15 f16
  have f17 := eq_prefix_site_frame .consBranch false (binaryArgs2 (cdrBranch8 (builtinHeader4 (applyDispatch false before))))
  have n17 := next n16 f17
  have dword := (congrFun (apply_dispatch_frame false before).registers .ax).trans word
  have hword := ((builtin_header_frame (applyDispatch false before)).registers .ax (by decide)).trans dword
  have dip := apply_atom_dispatch_ip word (by omega) entry false
  have hips := builtin_header_ips dword (by omega) dip
  have hip : (builtinHeader4 (applyDispatch false before)).ip=260 := by
    simpa only [if_neg notAtom] using hips.2.2.2
  have bips := binary_builtin_ips hword lower upper hip
  have a1ip : (binaryArgs1 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))).ip=278 := by
    simp [binaryArgs1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,bips.2.2.2.2.2.2.2]
  have a2ip : (binaryArgs2 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))).ip=279 := by
    simp only [binaryArgs2,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,setIp]
    rw [a1ip] <;> decide
  have control := binary_builtin_entry_control hword lower upper n6.1 hip
  have finalIp : (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))).ip=240 := by
    simpa only [if_pos sameTag] using control.2.2
  have s1 : RuntimeCore.Step (before) (applyTest false before) := ⟨false,apply_dispatch_site_step n0.1 .test (entry) false⟩
  have s2 : RuntimeCore.Step (applyTest false before) (applyDispatch false before) := ⟨false,apply_dispatch_site_step n1.1 .branch (apply_test_ip false entry) false⟩
  have s3 : RuntimeCore.Step (applyDispatch false before) (builtinHeader1 (applyDispatch false before)) := ⟨false,builtin_site_step n2.1 .limit (dip) false⟩
  have s4 : RuntimeCore.Step (builtinHeader1 (applyDispatch false before)) (builtinHeader2 (applyDispatch false before)) := ⟨false,builtin_site_step n3.1 .resolve (hips.1) false⟩
  have s5 : RuntimeCore.Step (builtinHeader2 (applyDispatch false before)) (builtinHeader3 (applyDispatch false before)) := ⟨false,builtin_site_step n4.1 .first (hips.2.1) false⟩
  have s6 : RuntimeCore.Step (builtinHeader3 (applyDispatch false before)) (builtinHeader4 (applyDispatch false before)) := ⟨false,builtin_site_step n5.1 .atomBranch (hips.2.2.1) false⟩
  have s7 : RuntimeCore.Step (builtinHeader4 (applyDispatch false before)) (cdrBranch1 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n6.1 .printCompare (hip) false⟩
  have s8 : RuntimeCore.Step (cdrBranch1 (builtinHeader4 (applyDispatch false before))) (cdrBranch2 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n7.1 .printBranch (bips.1) false⟩
  have s9 : RuntimeCore.Step (cdrBranch2 (builtinHeader4 (applyDispatch false before))) (cdrBranch3 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n8.1 .readCompare (bips.2.1) false⟩
  have s10 : RuntimeCore.Step (cdrBranch3 (builtinHeader4 (applyDispatch false before))) (cdrBranch4 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n9.1 .readBranch (bips.2.2.1) false⟩
  have s11 : RuntimeCore.Step (cdrBranch4 (builtinHeader4 (applyDispatch false before))) (cdrBranch5 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n10.1 .carCompare (bips.2.2.2.1) false⟩
  have s12 : RuntimeCore.Step (cdrBranch5 (builtinHeader4 (applyDispatch false before))) (cdrBranch6 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n11.1 .carBranch (bips.2.2.2.2.1) false⟩
  have s13 : RuntimeCore.Step (cdrBranch6 (builtinHeader4 (applyDispatch false before))) (cdrBranch7 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n12.1 .consCompare (bips.2.2.2.2.2.1) false⟩
  have s14 : RuntimeCore.Step (cdrBranch7 (builtinHeader4 (applyDispatch false before))) (cdrBranch8 (builtinHeader4 (applyDispatch false before))) := ⟨false,builtin_site_step n13.1 .cdrBranch (bips.2.2.2.2.2.2.1) false⟩
  have s15 : RuntimeCore.Step (cdrBranch8 (builtinHeader4 (applyDispatch false before))) (binaryArgs1 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))) := ⟨false,builtin_site_step n14.1 .tail (bips.2.2.2.2.2.2.2) false⟩
  have s16 : RuntimeCore.Step (binaryArgs1 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))) (binaryArgs2 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))) := ⟨false,builtin_site_step n15.1 .second (a1ip) false⟩
  have s17 : RuntimeCore.Step (binaryArgs2 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))) (binaryArgs3 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))) := ⟨false,builtin_site_step n16.1 .consBranch (a2ip) false⟩
  refine ⟨?_,n17.1,finalIp,n17.2⟩
  exact .cpu (by omega) s1 (eq_readonly_sp_outside f1) (.cpu (by rw [n1.2]; omega) s2 (eq_readonly_sp_outside f2) (.cpu (by rw [n2.2]; omega) s3 (eq_readonly_sp_outside f3) (.cpu (by have same : (builtinHeader1 (applyDispatch false before)).regs .sp=before.regs .sp := n3.2; rw [same]; omega) s4 (eq_readonly_sp_outside f4) (.cpu (by have same : (builtinHeader2 (applyDispatch false before)).regs .sp=before.regs .sp := n4.2; rw [same]; omega) s5 (eq_readonly_sp_outside f5) (.cpu (by have same : (builtinHeader3 (applyDispatch false before)).regs .sp=before.regs .sp := n5.2; rw [same]; omega) s6 (eq_readonly_sp_outside f6) (.cpu (by have same : (builtinHeader4 (applyDispatch false before)).regs .sp=before.regs .sp := n6.2; rw [same]; omega) s7 (eq_readonly_sp_outside f7) (.cpu (by have same : (cdrBranch1 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n7.2; rw [same]; omega) s8 (eq_readonly_sp_outside f8) (.cpu (by have same : (cdrBranch2 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n8.2; rw [same]; omega) s9 (eq_readonly_sp_outside f9) (.cpu (by have same : (cdrBranch3 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n9.2; rw [same]; omega) s10 (eq_readonly_sp_outside f10) (.cpu (by have same : (cdrBranch4 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n10.2; rw [same]; omega) s11 (eq_readonly_sp_outside f11) (.cpu (by have same : (cdrBranch5 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n11.2; rw [same]; omega) s12 (eq_readonly_sp_outside f12) (.cpu (by have same : (cdrBranch6 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n12.2; rw [same]; omega) s13 (eq_readonly_sp_outside f13) (.cpu (by have same : (cdrBranch7 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n13.2; rw [same]; omega) s14 (eq_readonly_sp_outside f14) (.cpu (by have same : (cdrBranch8 (builtinHeader4 (applyDispatch false before))).regs .sp=before.regs .sp := n14.2; rw [same]; omega) s15 (eq_readonly_sp_outside f15) (.cpu (by have same : (binaryArgs1 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))).regs .sp=before.regs .sp := n15.2; rw [same]; omega) s16 (eq_readonly_sp_outside f16) (.cpu (by have same : (binaryArgs2 (cdrBranch8 (builtinHeader4 (applyDispatch false before)))).regs .sp=before.regs .sp := n16.2; rw [same]; omega) s17 (eq_readonly_sp_outside f17) (.zero _ _)))))))))))))))))

end SectorLisp.X86.FirmwareAdmittedConsPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsPrefixDraft.cons_prefix17_admitted
