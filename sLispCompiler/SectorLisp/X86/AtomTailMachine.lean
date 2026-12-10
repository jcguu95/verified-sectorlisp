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
    by_cases flag : (atomTail1 firstAuxiliary st).flags.sign = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold atomTail3
  cases flag : (atomTail1 firstAuxiliary st).flags.sign <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

private structure AtomPrefixFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem atom_prefix_trans {a b c : State} (first : AtomPrefixFrame a b) (second : AtomPrefixFrame b c) :
    AtomPrefixFrame a c :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    (fun reg ax => (second.registers reg ax).trans (first.registers reg ax)),
    second.direction.trans first.direction,second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

private theorem atom_ip_frame (st : State) (target : Word) : AtomPrefixFrame st (setIp st target) :=
  ⟨rfl,rfl,by intro reg ax; rfl,rfl,rfl,rfl⟩
private theorem atom_test_frame (st : State) (left right : Word) (aux : Bool) (target : Word) :
    AtomPrefixFrame st (setIp (wordTestData st left right aux) target) :=
  ⟨rfl,rfl,by intro reg ax; rfl,rfl,rfl,rfl⟩
private theorem atom_branch_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    AtomPrefixFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact atom_ip_frame st _
private theorem atom_xor_frame (st : State) (value : Word) (aux : Bool) (target : Word) :
    AtomPrefixFrame st (setIp (wordXorData st .ax value aux) target) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax
  simp [wordXorData,setFlags,setReg,setIp,ax]
private theorem atom_byte_frame (st : State) (value : Byte) (target : Word) :
    AtomPrefixFrame st (setIp (byteMoveData st (.reg .al) value) target) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax
  cases reg <;> simp_all [byteMoveData,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setIp]
private theorem atom_ret_frame (st : State) : BuiltinReturnFrame st (execute .ret 1 st) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax sp
  simp [execute,setReg,setIp,sp]

/-- Actual RET/frame for both four-instruction branches. XOR may choose a
new AF independently of the preceding TEST. -/
theorem atom_tail_frame (firstAuxiliary lastAuxiliary : Bool) (st : State) :
    BuiltinReturnFrame st (atomTail4 firstAuxiliary lastAuxiliary st) := by
  have first : AtomPrefixFrame st (atomTail1 firstAuxiliary st) := atom_test_frame _ _ _ _ _
  have second : AtomPrefixFrame (atomTail1 firstAuxiliary st) (atomTail2 firstAuxiliary st) := atom_branch_frame _ _ _ _
  have third : AtomPrefixFrame (atomTail2 firstAuxiliary st) (atomTail3 firstAuxiliary lastAuxiliary st) := by
    unfold atomTail3
    by_cases flag : (atomTail1 firstAuxiliary st).flags.sign = true
    · simp only [if_pos flag]
      exact atom_xor_frame _ _ _ _
    · simp only [if_neg flag]
      exact atom_byte_frame _ _ _
  have preserved := atom_prefix_trans (atom_prefix_trans first second) third
  have returned : BuiltinReturnFrame (atomTail3 firstAuxiliary lastAuxiliary st) (atomTail4 firstAuxiliary lastAuxiliary st) := by
    unfold atomTail4
    by_cases flag : (atomTail1 firstAuxiliary st).flags.sign = true
    · simp only [if_pos flag]
      exact atom_ret_frame _
    · simp only [if_neg flag]
      exact atom_ret_frame _
  refine ⟨?_,?_,returned.memory.trans preserved.memory,returned.segments.trans preserved.segments,
    (fun reg ax sp => (returned.registers reg ax sp).trans (preserved.registers reg ax)),
    returned.direction.trans preserved.direction,returned.interrupt.trans preserved.interrupt,returned.trap.trans preserved.trap⟩
  · rw [returned.returned]
    unfold loadWord
    rw [preserved.memory,preserved.segments,preserved.registers .sp (by decide)]
  · rw [returned.stack,preserved.registers .sp (by decide)]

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
  simp only [builtinSiteLength] at branchFrame
  have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary st) := by
    intro i bound
    simpa only [atomTail2,branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := atom_tail_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      ArchitectureCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ArchitectureCore.base_step_lift ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (atomTail1 firstAuxiliary st).flags.sign with
  | false =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : ArchitectureCore.Step (atomTail2 firstAuxiliary st) (atomTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .truth secondIp lastAuxiliary
    have fourthStep : ArchitectureCore.Step (atomTail3 firstAuxiliary lastAuxiliary st) (atomTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .truthReturn thirdIp false
    exact .succ (lift loaded .atomTest entry firstAuxiliary)
      (.succ (lift firstCode .truthBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))
  | true =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : ArchitectureCore.Step (atomTail2 firstAuxiliary st) (atomTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .falseValue secondIp lastAuxiliary
    have fourthStep : ArchitectureCore.Step (atomTail3 firstAuxiliary lastAuxiliary st) (atomTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .falseReturn thirdIp false
    exact .succ (lift loaded .atomTest entry firstAuxiliary)
      (.succ (lift firstCode .truthBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))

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
      simp only [builtinSiteLength] at branchFrame
      have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary st) := by
        intro i bound
        simpa only [atomTail2,branchFrame.1,branchFrame.2] using firstCode i bound
      cases flag : (atomTail1 firstAuxiliary st).flags.sign with
      | false =>
        have secondIp : (atomTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .truth secondIp third
          have thirdSame := same.trans (show RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .truth)
              (builtinSiteLength .truth) (atomTail2 firstAuxiliary st) = atomTail3 firstAuxiliary lastAuxiliary st from by
            simp only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength])
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary st)
          simp only [builtinSiteLength] at thirdFrame
          have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by
            simpa [flag] using (atom_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := atom_tail_site_exact thirdCode .truthReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [atomTail4,flag,builtinSiteLength] using same⟩
      | true =>
        have secondIp : (atomTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .falseValue secondIp third
          have thirdSame := same.trans (show RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .falseValue)
              (builtinSiteLength .falseValue) (atomTail2 firstAuxiliary st) = atomTail3 firstAuxiliary lastAuxiliary st from by
            simp only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength])
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary st)
          simp only [builtinSiteLength] at thirdFrame
          have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by
            simpa [flag] using (atom_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := atom_tail_site_exact thirdCode .falseReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [atomTail4,flag,builtinSiteLength] using same⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.atom_tail_sign
#print axioms SectorLisp.X86.atom_tail_frame
#print axioms SectorLisp.X86.atom_tail_steps
#print axioms SectorLisp.X86.atom_tail_actual
