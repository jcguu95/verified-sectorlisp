import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.RuntimeEqFirstReturnRefinement

namespace SectorLisp.X86.FirmwareAdmittedEqForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE ONLY. No local Lean/remote host check. The three false auxiliary choices are
   used only for existence; the observed half below erases the SAME actual run. -/

private theorem site_sp (site : BuiltinSite) (aux : Bool) (st : State)
    (a : site ≠ .truthReturn) (b : site ≠ .falseReturn) (c : site ≠ .carReturn) :
    (RuntimeCore.execute aux (builtinSiteInstruction site) (builtinSiteLength site) st).regs .sp = st.regs .sp := by
  cases site <;> simp_all [builtinSiteInstruction,builtinSiteLength,RuntimeCore.execute,
    LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,
    setFlags,byteAluData,byteMoveData,writeByteLocation,writeByteReg,byteRegWord,
    byteRegHigh,lodswData,scaswData,wordXorData,wordTestData] <;> split <;> rfl

private theorem tail_ips {st : State} (entry : st.ip = 281) :
    (eqTail1 false st).ip = 283 ∧
    (eqTail2 false st).ip = (if (!(eqTail1 false st).flags.zero) then 371 else 285) ∧
    (eqTail3 false false st).ip = (if (!(eqTail1 false st).flags.zero) then 373 else 287) := by
  have first : (eqTail1 false st).ip = 283 := by
    simp [eqTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (eqTail2 false st).ip = (if (!(eqTail1 false st).flags.zero) then 371 else 285) := by
    unfold eqTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds]
    rw [first]
    by_cases flag : (!(eqTail1 false st).flags.zero) = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold eqTail3
  cases flag : (!(eqTail1 false st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals simp [second,flag,setIp,wordXorData,byteMoveData]

/-- The actual last four EQ instructions, including its real RET. -/
theorem eq_tail_admitted_first_return {Protected : Address → Prop} {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (upper : (st.regs .sp).toNat+1 < 32768) (world : BiosWorld) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      4 st (eqTail4 false false st) world world [] := by
  have ip := tail_ips entry
  have c1 : RuntimeCodeLoaded (eqTail1 false st) := code
  have f1 := builtin_site_memory_frame .equalTest false st
  have f2 := builtin_site_memory_frame .falseBranch false (eqTail1 false st)
  dsimp only [builtinSiteLength] at f2
  have c2 : RuntimeCodeLoaded (eqTail2 false st) := by
    intro i bound
    simpa only [eqTail2,builtinSiteLength,f2.1,f2.2] using c1 i bound
  have sp1 : (eqTail1 false st).regs .sp = st.regs .sp := site_sp .equalTest false st (by decide) (by decide) (by decide)
  have sp2 : (eqTail2 false st).regs .sp = st.regs .sp :=
    (site_sp .falseBranch false _ (by decide) (by decide) (by decide)).trans sp1
  have r0 : RuntimeCore.Step st (eqTail1 false st) := ⟨false,builtin_site_step code .equalTest entry false⟩
  have r1 : RuntimeCore.Step (eqTail1 false st) (eqTail2 false st) :=
    ⟨false,builtin_site_step c1 .falseBranch ip.1 false⟩
  have outside : ∀ {a b : State}, b.memory=a.memory → OutsideInterpreterWriteFrame a b := by
    intro a b same point protectedPoint
    exact congrFun same point
  have crossed : (st.regs .sp).toNat < ((eqTail4 false false st).regs .sp).toNat := by
    rw [(eq_tail_frame false false st).stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    omega
  cases flag : (!(eqTail1 false st).flags.zero) with
  | false =>
    have i2 : (eqTail2 false st).ip=285 := by simpa [flag] using ip.2.1
    have i3 : (eqTail3 false false st).ip=287 := by simpa [flag] using ip.2.2
    have f3 := builtin_site_memory_frame .truth false (eqTail2 false st)
    dsimp only [builtinSiteLength] at f3
    have f4 := builtin_site_memory_frame .truthReturn false (eqTail3 false false st)
    have c3 : RuntimeCodeLoaded (eqTail3 false false st) := by
      intro i bound
      simpa [eqTail3,flag,builtinSiteLength,f3.1,f3.2] using c2 i bound
    have sp3 : (eqTail3 false false st).regs .sp=st.regs .sp := by
      simpa [eqTail3,flag,builtinSiteLength] using
        (site_sp .truth false (eqTail2 false st) (by decide) (by decide) (by decide)).trans sp2
    have r2 : RuntimeCore.Step (eqTail2 false st) (eqTail3 false false st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using
        (show RuntimeCore.Step _ _ from ⟨false,builtin_site_step c2 .truth i2 false⟩)
    have r3 : RuntimeCore.Step (eqTail3 false false st) (eqTail4 false false st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using
        (show RuntimeCore.Step _ _ from ⟨false,builtin_site_step c3 .truthReturn i3 false⟩)
    have o2 : OutsideInterpreterWriteFrame (eqTail2 false st) (eqTail3 false false st) := by
      apply outside
      simpa [eqTail3,flag,builtinSiteLength] using f3.1
    have o3 : OutsideInterpreterWriteFrame (eqTail3 false false st) (eqTail4 false false st) := by
      apply outside
      simpa [eqTail4,flag,builtinSiteLength] using f4.1
    exact .cpu (by omega) r0 (outside f1.1)
      (.cpu (by rw [sp1]; omega) r1 (outside f2.1)
        (.cpu (by rw [sp2]; omega) r2 o2 (.cpu (by rw [sp3]; omega) r3 o3 (.done crossed))))
  | true =>
    have i2 : (eqTail2 false st).ip=371 := by simpa [flag] using ip.2.1
    have i3 : (eqTail3 false false st).ip=373 := by simpa [flag] using ip.2.2
    have f3 := builtin_site_memory_frame .falseValue false (eqTail2 false st)
    dsimp only [builtinSiteLength] at f3
    have f4 := builtin_site_memory_frame .falseReturn false (eqTail3 false false st)
    have c3 : RuntimeCodeLoaded (eqTail3 false false st) := by
      intro i bound
      simpa [eqTail3,flag,builtinSiteLength,f3.1,f3.2] using c2 i bound
    have sp3 : (eqTail3 false false st).regs .sp=st.regs .sp := by
      simpa [eqTail3,flag,builtinSiteLength] using
        (site_sp .falseValue false (eqTail2 false st) (by decide) (by decide) (by decide)).trans sp2
    have r2 : RuntimeCore.Step (eqTail2 false st) (eqTail3 false false st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using
        (show RuntimeCore.Step _ _ from ⟨false,builtin_site_step c2 .falseValue i2 false⟩)
    have r3 : RuntimeCore.Step (eqTail3 false false st) (eqTail4 false false st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using
        (show RuntimeCore.Step _ _ from ⟨false,builtin_site_step c3 .falseReturn i3 false⟩)
    have o2 : OutsideInterpreterWriteFrame (eqTail2 false st) (eqTail3 false false st) := by
      apply outside
      simpa [eqTail3,flag,builtinSiteLength] using f3.1
    have o3 : OutsideInterpreterWriteFrame (eqTail3 false false st) (eqTail4 false false st) := by
      apply outside
      simpa [eqTail4,flag,builtinSiteLength] using f4.1
    exact .cpu (by omega) r0 (outside f1.1)
      (.cpu (by rw [sp1]; omega) r1 (outside f2.1)
        (.cpu (by rw [sp2]; omega) r2 o2 (.cpu (by rw [sp3]; omega) r3 o3 (.done crossed))))

end SectorLisp.X86.FirmwareAdmittedEqForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEqForwardDraft.eq_tail_admitted_first_return
