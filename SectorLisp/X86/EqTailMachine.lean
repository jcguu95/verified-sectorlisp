import SectorLisp.X86.BuiltinMachine
import SectorLisp.X86.BuiltinReturnPost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def eqTail1 (auxiliary : Bool) (st : State) := RuntimeCore.execute auxiliary (builtinSiteInstruction .equalTest) 2 st
def eqTail2 (auxiliary : Bool) (st : State) := RuntimeCore.execute false (builtinSiteInstruction .falseBranch) 2 (eqTail1 auxiliary st)
def eqTail3 (firstAuxiliary lastAuxiliary : Bool) (st : State) :=
  if (!(eqTail1 firstAuxiliary st).flags.zero) then
    RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .falseValue) 2 (eqTail2 firstAuxiliary st)
  else RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .truth) 2 (eqTail2 firstAuxiliary st)
def eqTail4 (firstAuxiliary lastAuxiliary : Bool) (st : State) :=
  if (!(eqTail1 firstAuxiliary st).flags.zero) then
    RuntimeCore.execute false (builtinSiteInstruction .falseReturn) 1 (eqTail3 firstAuxiliary lastAuxiliary st)
  else RuntimeCore.execute false (builtinSiteInstruction .truthReturn) 1 (eqTail3 firstAuxiliary lastAuxiliary st)

/-- Defined ZF reflects XOR's actual input-word identity; AF is arbitrary. -/
theorem eq_tail_zero (auxiliary : Bool) (st : State) :
    (eqTail1 auxiliary st).flags.zero = true ↔ st.regs .ax = st.regs .di := by
  change (((st.regs .ax ^^^ st.regs .di) == 0) = true) ↔ _
  rw [beq_iff_eq]
  constructor
  · intro zero
    have doubled := congrArg (fun value : Word => value ^^^ st.regs .di) zero
    simpa [BitVec.xor_assoc] using doubled
  · intro same
    rw [same]
    simp

private theorem eq_tail_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 281) :
    (eqTail1 firstAuxiliary st).ip = 283 ∧
    (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) ∧
    (eqTail3 firstAuxiliary lastAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 373 else 287) := by
  have first : (eqTail1 firstAuxiliary st).ip = 283 := by
    simp [eqTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) := by
    unfold eqTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    cases (!(eqTail1 firstAuxiliary st).flags.zero) <;> decide
  refine ⟨first,second,?_⟩
  unfold eqTail3
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (rw [second,flag] <;> decide)

/-- Actual RET/frame for both four-instruction branches. XOR may choose a
new AF independently of the preceding XOR. -/
theorem eq_tail_frame (firstAuxiliary lastAuxiliary : Bool) (st : State) :
    BuiltinReturnFrame st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  unfold eqTail4 eqTail3
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    unfold eqTail2 eqTail1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
    split <;> refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  all_goals
    intro reg apartAx apartSp
    cases reg <;> simp_all [setReg,setFlags,setIp,byteMoveData,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,wordXorData,wordTestData]

private theorem eq_tail_site_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site))
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .atomTest) (notFalse : site ≠ .falseValue)
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded site entry actual
  exact same.trans (builtin_site_action_fixed site auxiliary st notEqual notAtom notFalse)

/-- Both actual branches have four decoded instructions. There is no desired
truth-value oracle standing in for the XOR, byte MOV, XOR or RET. -/
theorem eq_tail_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (firstAuxiliary lastAuxiliary : Bool) : ArchitectureCore.Steps 4 st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary st)
  have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
    intro i bound
    simpa [branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := eq_tail_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      ArchitectureCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ArchitectureCore.base_step_lift ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero)
  | false =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    simpa only [eqTail4,eqTail3,flag,Bool.false_eq_true,if_false,if_true] using
      ArchitectureCore.Steps.succ (lift loaded .equalTest entry firstAuxiliary)
        (ArchitectureCore.Steps.succ (lift firstCode .falseBranch ips.1 false)
          (ArchitectureCore.Steps.succ (lift secondCode .truth secondIp lastAuxiliary)
            (ArchitectureCore.Steps.succ (lift thirdCode .truthReturn thirdIp false) (ArchitectureCore.Steps.zero _))))
  | true =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary st)
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    simpa only [eqTail4,eqTail3,flag,Bool.false_eq_true,if_false,if_true] using
      ArchitectureCore.Steps.succ (lift loaded .equalTest entry firstAuxiliary)
        (ArchitectureCore.Steps.succ (lift firstCode .falseBranch ips.1 false)
          (ArchitectureCore.Steps.succ (lift secondCode .falseValue secondIp lastAuxiliary)
            (ArchitectureCore.Steps.succ (lift thirdCode .falseReturn thirdIp false) (ArchitectureCore.Steps.zero _))))

/-- The two observed XOR actions retain their independently chosen AF.
The truth MOV ignores its action's auxiliary parameter. -/
theorem eq_tail_actual {st out : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (actual : ArchitectureCore.Steps 4 st out) : ∃ firstAuxiliary lastAuxiliary, out = eqTail4 firstAuxiliary lastAuxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨firstAuxiliary,same⟩ := builtin_site_cases loaded .equalTest entry first
    cases same
    have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary st) := loaded
    have ips := eq_tail_ips firstAuxiliary false entry
    cases tail with
    | succ second tail =>
      have same := eq_tail_site_exact firstCode .falseBranch ips.1 (by decide) (by decide) (by decide) second
      cases same
      have branchFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary st)
      have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
        intro i bound
        simpa [branchFrame.1,branchFrame.2] using firstCode i bound
      cases flag : (!(eqTail1 firstAuxiliary st).flags.zero)
      | false =>
        have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .truth secondIp third
          have thirdSame : _ = eqTail3 firstAuxiliary lastAuxiliary st := by simpa [eqTail3,flag] using same
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
          have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by
            simpa [flag] using (eq_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := eq_tail_site_exact thirdCode .truthReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [eqTail4,flag] using same⟩
      | true =>
        have secondIp : (eqTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .falseValue secondIp third
          have thirdSame : _ = eqTail3 firstAuxiliary lastAuxiliary st := by simpa [eqTail3,flag] using same
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary st)
          have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by
            simpa [flag] using (eq_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := eq_tail_site_exact thirdCode .falseReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [eqTail4,flag] using same⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eq_tail_zero
#print axioms SectorLisp.X86.eq_tail_frame
#print axioms SectorLisp.X86.eq_tail_steps
#print axioms SectorLisp.X86.eq_tail_actual
