import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.AtomTailMachine

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual builtin CPU head retains the AF choice from its decoded
step. In particular TEST and XOR cannot be replaced by a fixed AF action.
The original first-stop tail, count, world and events remain unchanged. -/
theorem builtin_variable_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : BuiltinSite)
    (entry : before.ip=BitVec.ofNat 16 (builtinSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (builtinSiteOffset site) (builtinSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := builtin_site_certificate site ((fetch before).drop (builtinSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := builtin_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

private theorem observed_atom_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 367) :
    (atomTail1 firstAuxiliary st).ip = 369 ∧
    (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) ∧
    (atomTail3 firstAuxiliary lastAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 373 else 287) := by
  have first : (atomTail1 firstAuxiliary st).ip = 369 := by
    simp [atomTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) := by
    unfold atomTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    by_cases flag : (atomTail1 firstAuxiliary st).flags.sign = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold atomTail3
  cases flag : (atomTail1 firstAuxiliary st).flags.sign <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

private theorem observed_atom_branch_stack (before : State) (condition : Condition) (offset : Word) (length : Nat) :
    (execute (.branch condition offset) length before).regs .sp=before.regs .sp := by
  change (if conditionHolds before.flags condition then
    setIp (setIp before (before.ip+BitVec.ofNat 16 length)) (before.ip+BitVec.ofNat 16 length+offset)
    else setIp before (before.ip+BitVec.ofNat 16 length)).regs .sp=before.regs .sp
  split <;> rfl

/-- Any actual ATOM tail first return has four instructions. TEST DI fixes
SF from the actual pointer word and independently chosen TEST/XOR AF is kept.
Both JNS paths preserve SP until the real nonwrapping RET, which forces the
same retained first-stop tail to end. No semantic boolean or count is assumed. -/
theorem atom_builtin_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=367)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ firstAuxiliary lastAuxiliary, count=4 ∧ actual=atomTail4 firstAuxiliary lastAuxiliary before ∧
      after=world ∧ events=[] ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world after events := by
  obtain ⟨firstAuxiliary,count1,cost1,tail1⟩ := builtin_variable_until_cpu_head code .atomTest entry (by simp) observed
  change BiosExecutionUntil _ count1 (atomTail1 firstAuxiliary before) actual world after events at tail1
  have firstCode : RuntimeCodeLoaded (atomTail1 firstAuxiliary before) := code
  have firstSp : (atomTail1 firstAuxiliary before).regs .sp=before.regs .sp := rfl
  have ips := observed_atom_ips firstAuxiliary false entry
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head firstCode .truthBranch ips.1
    (by simpa only [firstSp] using Nat.lt_irrefl (before.regs .sp).toNat)
    (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil _ count2 (atomTail2 firstAuxiliary before) actual world after events at tail2
  have secondFrame := builtin_site_memory_frame .truthBranch false (atomTail1 firstAuxiliary before)
  simp only [builtinSiteLength] at secondFrame
  have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary before) := by
    intro index inside
    simpa only [atomTail2,secondFrame.1,secondFrame.2] using firstCode index inside
  have secondSp : (atomTail2 firstAuxiliary before).regs .sp=before.regs .sp :=
    (observed_atom_branch_stack (atomTail1 firstAuxiliary before) .notSign (signedByte 170) 2).trans firstSp
  cases flag : (atomTail1 firstAuxiliary before).flags.sign with
  | false =>
    have secondIp : (atomTail2 firstAuxiliary before).ip=285 := by simpa [flag] using ips.2.1
    obtain ⟨lastAuxiliary,count3,cost3,valueTail⟩ := builtin_variable_until_cpu_head secondCode .truth secondIp
      (by simpa only [secondSp] using Nat.lt_irrefl (before.regs .sp).toNat) tail2
    have tail3 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) count3 (atomTail3 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using valueTail
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary before)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary before) := by
      intro index inside
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode index inside
    have thirdSp : (atomTail3 firstAuxiliary lastAuxiliary before).regs .sp=before.regs .sp := by
      simp [atomTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,
        byteMoveData,RuntimeCore.readByteSource,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setFlags,setIp,secondSp]
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary before).ip=287 := by
      simpa [flag] using (observed_atom_ips firstAuxiliary lastAuxiliary entry).2.2
    obtain ⟨remaining,cost4,retTail⟩ := builtin_fixed_until_cpu_head thirdCode .truthReturn thirdIp
      (by simpa only [thirdSp] using Nat.lt_irrefl (before.regs .sp).toNat)
      (by decide) (by decide) (by decide) tail3
    have tail4 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) remaining (atomTail4 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using retTail
    have crossed : (before.regs .sp).toNat<((atomTail4 firstAuxiliary lastAuxiliary before).regs .sp).toNat := by
      rw [(atom_tail_frame firstAuxiliary lastAuxiliary before).stack]
      have two : (2 : Word).toNat=2 := by decide
      simp only [BitVec.toNat_add,two]
      omega
    have stopped := bios_until_at_stop tail4 crossed
    exact ⟨firstAuxiliary,lastAuxiliary,by have zero := stopped.1; omega,stopped.2.1.symm,
      stopped.2.2.1.symm,stopped.2.2.2,bios_until_steps observed,bios_until_raw observed⟩
  | true =>
    have secondIp : (atomTail2 firstAuxiliary before).ip=371 := by simpa [flag] using ips.2.1
    obtain ⟨lastAuxiliary,count3,cost3,valueTail⟩ := builtin_variable_until_cpu_head secondCode .falseValue secondIp
      (by simpa only [secondSp] using Nat.lt_irrefl (before.regs .sp).toNat) tail2
    have tail3 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) count3 (atomTail3 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using valueTail
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary before)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary before) := by
      intro index inside
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode index inside
    have thirdSp : (atomTail3 firstAuxiliary lastAuxiliary before).regs .sp=before.regs .sp := by
      simp [atomTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,
        byteMoveData,RuntimeCore.readByteSource,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setFlags,setIp,secondSp]
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary before).ip=373 := by
      simpa [flag] using (observed_atom_ips firstAuxiliary lastAuxiliary entry).2.2
    obtain ⟨remaining,cost4,retTail⟩ := builtin_fixed_until_cpu_head thirdCode .falseReturn thirdIp
      (by simpa only [thirdSp] using Nat.lt_irrefl (before.regs .sp).toNat)
      (by decide) (by decide) (by decide) tail3
    have tail4 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) remaining (atomTail4 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using retTail
    have crossed : (before.regs .sp).toNat<((atomTail4 firstAuxiliary lastAuxiliary before).regs .sp).toNat := by
      rw [(atom_tail_frame firstAuxiliary lastAuxiliary before).stack]
      have two : (2 : Word).toNat=2 := by decide
      simp only [BitVec.toNat_add,two]
      omega
    have stopped := bios_until_at_stop tail4 crossed
    exact ⟨firstAuxiliary,lastAuxiliary,by have zero := stopped.1; omega,stopped.2.1.symm,
      stopped.2.2.1.symm,stopped.2.2.2,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_variable_until_cpu_head
#print axioms SectorLisp.X86.atom_builtin_observed_first_return
