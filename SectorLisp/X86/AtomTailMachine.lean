import SectorLisp.X86.BuiltinMachine
import SectorLisp.X86.BuiltinReturnPost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def atomTail1 (auxiliary : Bool) (st : State) := RuntimeCore.execute auxiliary (builtinSiteInstruction .atomTest) 2 st
def atomTail2 (auxiliary : Bool) (st : State) := RuntimeCore.execute false (builtinSiteInstruction .truthBranch) 2 (atomTail1 auxiliary st)
def atomTail3 (firstAuxiliary lastAuxiliary : Bool) (st : State) :=
  if (atomTail1 firstAuxiliary st).flags.sign then
    RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .falseValue) 2 (atomTail2 firstAuxiliary st)
  else RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .truth) 2 (atomTail2 firstAuxiliary st)
def atomTail4 (firstAuxiliary lastAuxiliary : Bool) (st : State) :=
  if (atomTail1 firstAuxiliary st).flags.sign then
    RuntimeCore.execute false (builtinSiteInstruction .falseReturn) 1 (atomTail3 firstAuxiliary lastAuxiliary st)
  else RuntimeCore.execute false (builtinSiteInstruction .truthReturn) 1 (atomTail3 firstAuxiliary lastAuxiliary st)

/-- Defined SF depends only on the actual DI word; TEST AF remains arbitrary. -/
theorem atom_tail_sign (auxiliary : Bool) (st : State) :
    (atomTail1 auxiliary st).flags.sign = decide (32768 ≤ (st.regs .di).toNat) := by
  change decide (32768 ≤ (st.regs .di &&& st.regs .di).toNat) = _
  have same : st.regs .di &&& st.regs .di = st.regs .di := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]

private theorem atom_tail_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 367) :
    (atomTail1 firstAuxiliary st).ip = 369 ∧
    (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) ∧
    (atomTail3 firstAuxiliary lastAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 373 else 287) := by
  have first : (atomTail1 firstAuxiliary st).ip = 369 := by
    simp [atomTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) := by
    unfold atomTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    cases (atomTail1 firstAuxiliary st).flags.sign <;> decide
  refine ⟨first,second,?_⟩
  unfold atomTail3
  cases flag : (atomTail1 firstAuxiliary st).flags.sign <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (rw [second,flag] <;> decide)

/-- Actual RET/frame for both four-instruction branches. XOR may choose a
new AF independently of the preceding TEST. -/
theorem atom_tail_frame (firstAuxiliary lastAuxiliary : Bool) (st : State) :
    BuiltinReturnFrame st (atomTail4 firstAuxiliary lastAuxiliary st) := by
  unfold atomTail4 atomTail3
  cases flag : (atomTail1 firstAuxiliary st).flags.sign <;>
    simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    unfold atomTail2 atomTail1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
    split <;> refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  all_goals
    intro reg apartAx apartSp
    cases reg <;> simp_all [setReg,setFlags,setIp,byteMoveData,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,wordXorData,wordTestData]

private theorem atom_tail_site_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site))
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .atomTest) (notFalse : site ≠ .falseValue)
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded site entry actual
  exact same.trans (builtin_site_action_fixed site auxiliary st notEqual notAtom notFalse)

/-- Both actual branches have four decoded instructions. There is no desired
truth-value oracle standing in for the TEST, byte MOV, XOR or RET. -/
theorem atom_tail_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 367)
    (firstAuxiliary lastAuxiliary : Bool) : ArchitectureCore.Steps 4 st (atomTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (atomTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .truthBranch false (atomTail1 firstAuxiliary st)
  have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary st) := by
    intro i bound
    simpa [branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := atom_tail_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      ArchitectureCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ArchitectureCore.base_step_lift ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (atomTail1 firstAuxiliary st).flags.sign
  | false =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary st)
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    simpa only [atomTail4,atomTail3,flag,Bool.false_eq_true,if_false,if_true] using
      ArchitectureCore.Steps.succ (lift loaded .atomTest entry firstAuxiliary)
        (ArchitectureCore.Steps.succ (lift firstCode .truthBranch ips.1 false)
          (ArchitectureCore.Steps.succ (lift secondCode .truth secondIp lastAuxiliary)
            (ArchitectureCore.Steps.succ (lift thirdCode .truthReturn thirdIp false) (ArchitectureCore.Steps.zero _))))
  | true =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary st)
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    simpa only [atomTail4,atomTail3,flag,Bool.false_eq_true,if_false,if_true] using
      ArchitectureCore.Steps.succ (lift loaded .atomTest entry firstAuxiliary)
        (ArchitectureCore.Steps.succ (lift firstCode .truthBranch ips.1 false)
          (ArchitectureCore.Steps.succ (lift secondCode .falseValue secondIp lastAuxiliary)
            (ArchitectureCore.Steps.succ (lift thirdCode .falseReturn thirdIp false) (ArchitectureCore.Steps.zero _))))

/-- An observed TEST and observed XOR retain their independently chosen AF.
The truth MOV ignores its action's auxiliary parameter. -/
theorem atom_tail_actual {st out : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 367)
    (actual : ArchitectureCore.Steps 4 st out) : ∃ firstAuxiliary lastAuxiliary, out = atomTail4 firstAuxiliary lastAuxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨firstAuxiliary,same⟩ := builtin_site_cases loaded .atomTest entry first
    cases same
    have firstCode : RuntimeCodeLoaded (atomTail1 firstAuxiliary st) := loaded
    have ips := atom_tail_ips firstAuxiliary false entry
    cases tail with
    | succ second tail =>
      have same := atom_tail_site_exact firstCode .truthBranch ips.1 (by decide) (by decide) (by decide) second
      cases same
      have branchFrame := builtin_site_memory_frame .truthBranch false (atomTail1 firstAuxiliary st)
      have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary st) := by
        intro i bound
        simpa [branchFrame.1,branchFrame.2] using firstCode i bound
      cases flag : (atomTail1 firstAuxiliary st).flags.sign
      | false =>
        have secondIp : (atomTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .truth secondIp third
          have thirdSame : _ = atomTail3 firstAuxiliary lastAuxiliary st := by simpa [atomTail3,flag] using same
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary st)
          have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by
            simpa [flag] using (atom_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := atom_tail_site_exact thirdCode .truthReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [atomTail4,flag] using same⟩
      | true =>
        have secondIp : (atomTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .falseValue secondIp third
          have thirdSame : _ = atomTail3 firstAuxiliary lastAuxiliary st := by simpa [atomTail3,flag] using same
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary st)
          have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by
            simpa [flag] using (atom_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := atom_tail_site_exact thirdCode .falseReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [atomTail4,flag] using same⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.atom_tail_sign
#print axioms SectorLisp.X86.atom_tail_frame
#print axioms SectorLisp.X86.atom_tail_steps
#print axioms SectorLisp.X86.atom_tail_actual
