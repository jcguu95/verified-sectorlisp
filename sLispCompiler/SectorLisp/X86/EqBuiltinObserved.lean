import SectorLisp.X86.AtomBuiltinObserved
import SectorLisp.X86.EqTailMachine

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_eq_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 281) :
    (eqTail1 firstAuxiliary st).ip = 283 ∧
    (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) ∧
    (eqTail3 firstAuxiliary lastAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 373 else 287) := by
  have first : (eqTail1 firstAuxiliary st).ip = 283 := by
    simp [eqTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) := by
    unfold eqTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    by_cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold eqTail3
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

private theorem observed_eq_branch_stack (before : State) (condition : Condition) (offset : Word) (length : Nat) :
    (execute (.branch condition offset) length before).regs .sp=before.regs .sp := by
  change (if conditionHolds before.flags condition then
    setIp (setIp before (before.ip+BitVec.ofNat 16 length)) (before.ip+BitVec.ofNat 16 length+offset)
    else setIp before (before.ip+BitVec.ofNat 16 length)).regs .sp=before.regs .sp
  split <;> rfl

/-- The actual XOR AX,DI ZF selects the equal/unequal path. Both XOR
auxiliary choices remain independent, all four instructions consume pinned
bytes, and no semantic boolean or observed success supplies this runtime trace. -/
theorem observed_eq_tail_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (firstAuxiliary lastAuxiliary : Bool) : RuntimeCore.Steps 4 st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary st)
  simp only [builtinSiteLength] at branchFrame
  have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
    intro i bound
    simpa only [eqTail2,branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := observed_eq_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      RuntimeCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) with
  | false =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .truth secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .truthReturn thirdIp false
    exact .succ (lift loaded .equalTest entry firstAuxiliary)
      (.succ (lift firstCode .falseBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))
  | true =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .falseValue secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .falseReturn thirdIp false
    exact .succ (lift loaded .equalTest entry firstAuxiliary)
      (.succ (lift firstCode .falseBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))

/-- Any actual EQ tail first return has four instructions. Its actual
XOR ZF selects MOV AL4 versus XOR AX,AX, with independent AF choices.
Intermediate SP preservation and the real RET force the same retained tail
to end, deriving the count, endpoint, unchanged world and empty events. -/
theorem eq_builtin_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=281)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ firstAuxiliary lastAuxiliary, count=4 ∧ actual=eqTail4 firstAuxiliary lastAuxiliary before ∧
      after=world ∧ events=[] ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world after events := by
  obtain ⟨firstAuxiliary,count1,cost1,tail1⟩ := builtin_variable_until_cpu_head code .equalTest entry (by simp) observed
  change BiosExecutionUntil _ count1 (eqTail1 firstAuxiliary before) actual world after events at tail1
  have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary before) := code
  have firstSp : (eqTail1 firstAuxiliary before).regs .sp=before.regs .sp := rfl
  have ips := observed_eq_ips firstAuxiliary false entry
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head firstCode .falseBranch ips.1
    (by simpa only [firstSp] using Nat.lt_irrefl (before.regs .sp).toNat)
    (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil _ count2 (eqTail2 firstAuxiliary before) actual world after events at tail2
  have secondFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary before)
  simp only [builtinSiteLength] at secondFrame
  have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary before) := by
    intro index inside
    simpa only [eqTail2,secondFrame.1,secondFrame.2] using firstCode index inside
  have secondSp : (eqTail2 firstAuxiliary before).regs .sp=before.regs .sp :=
    (observed_eq_branch_stack (eqTail1 firstAuxiliary before) .notEqual (signedByte 86) 2).trans firstSp
  cases flag : (!(eqTail1 firstAuxiliary before).flags.zero) with
  | false =>
    have secondIp : (eqTail2 firstAuxiliary before).ip=285 := by simpa [flag] using ips.2.1
    obtain ⟨lastAuxiliary,count3,cost3,valueTail⟩ := builtin_variable_until_cpu_head secondCode .truth secondIp
      (by simpa only [secondSp] using Nat.lt_irrefl (before.regs .sp).toNat) tail2
    have tail3 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) count3 (eqTail3 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using valueTail
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary before)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary before) := by
      intro index inside
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode index inside
    have thirdSp : (eqTail3 firstAuxiliary lastAuxiliary before).regs .sp=before.regs .sp := by
      simp [eqTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,
        byteMoveData,RuntimeCore.readByteSource,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setFlags,setIp,secondSp]
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary before).ip=287 := by
      simpa [flag] using (observed_eq_ips firstAuxiliary lastAuxiliary entry).2.2
    obtain ⟨remaining,cost4,retTail⟩ := builtin_fixed_until_cpu_head thirdCode .truthReturn thirdIp
      (by simpa only [thirdSp] using Nat.lt_irrefl (before.regs .sp).toNat)
      (by decide) (by decide) (by decide) tail3
    have tail4 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) remaining (eqTail4 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using retTail
    have crossed : (before.regs .sp).toNat<((eqTail4 firstAuxiliary lastAuxiliary before).regs .sp).toNat := by
      rw [(eq_tail_frame firstAuxiliary lastAuxiliary before).stack]
      have two : (2 : Word).toNat = 2 := by decide
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
      omega
    have stopped := bios_until_at_stop tail4 crossed
    exact ⟨firstAuxiliary,lastAuxiliary,by have zero := stopped.1; omega,stopped.2.1.symm,
      stopped.2.2.1.symm,stopped.2.2.2,bios_until_steps observed,bios_until_raw observed⟩
  | true =>
    have secondIp : (eqTail2 firstAuxiliary before).ip=371 := by simpa [flag] using ips.2.1
    obtain ⟨lastAuxiliary,count3,cost3,valueTail⟩ := builtin_variable_until_cpu_head secondCode .falseValue secondIp
      (by simpa only [secondSp] using Nat.lt_irrefl (before.regs .sp).toNat) tail2
    have tail3 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) count3 (eqTail3 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using valueTail
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary before)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary before) := by
      intro index inside
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode index inside
    have thirdSp : (eqTail3 firstAuxiliary lastAuxiliary before).regs .sp=before.regs .sp := by
      simp [eqTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,
        byteMoveData,RuntimeCore.readByteSource,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setFlags,setIp,secondSp]
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary before).ip=373 := by
      simpa [flag] using (observed_eq_ips firstAuxiliary lastAuxiliary entry).2.2
    obtain ⟨remaining,cost4,retTail⟩ := builtin_fixed_until_cpu_head thirdCode .falseReturn thirdIp
      (by simpa only [thirdSp] using Nat.lt_irrefl (before.regs .sp).toNat)
      (by decide) (by decide) (by decide) tail3
    have tail4 : BiosExecutionUntil (fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) remaining (eqTail4 firstAuxiliary lastAuxiliary before) actual world after events := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using retTail
    have crossed : (before.regs .sp).toNat<((eqTail4 firstAuxiliary lastAuxiliary before).regs .sp).toNat := by
      rw [(eq_tail_frame firstAuxiliary lastAuxiliary before).stack]
      have two : (2 : Word).toNat = 2 := by decide
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
      omega
    have stopped := bios_until_at_stop tail4 crossed
    exact ⟨firstAuxiliary,lastAuxiliary,by have zero := stopped.1; omega,stopped.2.1.symm,
      stopped.2.2.1.symm,stopped.2.2.2,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.observed_eq_tail_runtime
#print axioms SectorLisp.X86.eq_builtin_observed_first_return
