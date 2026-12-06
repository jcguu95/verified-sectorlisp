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
    by_cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold eqTail3
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

private structure EqPrefixFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem eq_prefix_trans {a b c : State} (first : EqPrefixFrame a b) (second : EqPrefixFrame b c) :
    EqPrefixFrame a c :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    (fun reg ax => (second.registers reg ax).trans (first.registers reg ax)),
    second.direction.trans first.direction,second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

private theorem eq_ip_frame (st : State) (target : Word) : EqPrefixFrame st (setIp st target) :=
  ⟨rfl,rfl,by intro reg ax; rfl,rfl,rfl,rfl⟩
private theorem eq_test_frame (st : State) (left right : Word) (aux : Bool) (target : Word) :
    EqPrefixFrame st (setIp (wordTestData st left right aux) target) :=
  ⟨rfl,rfl,by intro reg ax; rfl,rfl,rfl,rfl⟩
private theorem eq_branch_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    EqPrefixFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact eq_ip_frame st _
private theorem eq_xor_frame (st : State) (value : Word) (aux : Bool) (target : Word) :
    EqPrefixFrame st (setIp (wordXorData st .ax value aux) target) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax
  simp [wordXorData,setFlags,setReg,setIp,ax]
private theorem eq_byte_frame (st : State) (value : Byte) (target : Word) :
    EqPrefixFrame st (setIp (byteMoveData st (.reg .al) value) target) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax
  cases reg <;> simp_all [byteMoveData,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setIp]
private theorem eq_ret_frame (st : State) : BuiltinReturnFrame st (execute .ret 1 st) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg ax sp
  simp [execute,setReg,setIp,sp]

/-- Actual RET/frame for both four-instruction branches. XOR may choose a
new AF independently of the preceding XOR. -/
theorem eq_tail_frame (firstAuxiliary lastAuxiliary : Bool) (st : State) :
    BuiltinReturnFrame st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  have first : EqPrefixFrame st (eqTail1 firstAuxiliary st) := eq_xor_frame _ _ _ _
  have second : EqPrefixFrame (eqTail1 firstAuxiliary st) (eqTail2 firstAuxiliary st) := eq_branch_frame _ _ _ _
  have third : EqPrefixFrame (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
    unfold eqTail3
    by_cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) = true
    · simp only [if_pos flag]
      exact eq_xor_frame _ _ _ _
    · simp only [if_neg flag]
      exact eq_byte_frame _ _ _
  have preserved := eq_prefix_trans (eq_prefix_trans first second) third
  have returned : BuiltinReturnFrame (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
    unfold eqTail4
    by_cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) = true
    · simp only [if_pos flag]
      exact eq_ret_frame _
    · simp only [if_neg flag]
      exact eq_ret_frame _
  refine ⟨?_,?_,returned.memory.trans preserved.memory,returned.segments.trans preserved.segments,
    (fun reg ax sp => (returned.registers reg ax sp).trans (preserved.registers reg ax)),
    returned.direction.trans preserved.direction,returned.interrupt.trans preserved.interrupt,returned.trap.trans preserved.trap⟩
  · rw [returned.returned]
    unfold loadWord
    rw [preserved.memory,preserved.segments,preserved.registers .sp (by decide)]
  · rw [returned.stack,preserved.registers .sp (by decide)]

private theorem eq_tail_site_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site))
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .equalTest) (notFalse : site ≠ .falseValue)
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded site entry actual
  exact same.trans (builtin_site_action_fixed site auxiliary st notEqual notAtom notFalse)

/-- Both actual branches have four decoded instructions. There is no desired
truth-value oracle standing in for the TEST, byte MOV, XOR or RET. -/
theorem eq_tail_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (firstAuxiliary lastAuxiliary : Bool) : ArchitectureCore.Steps 4 st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary st)
  simp only [builtinSiteLength] at branchFrame
  have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
    intro i bound
    simpa only [eqTail2,branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := eq_tail_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      ArchitectureCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ArchitectureCore.base_step_lift ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) with
  | false =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : ArchitectureCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .truth secondIp lastAuxiliary
    have fourthStep : ArchitectureCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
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
    have thirdStep : ArchitectureCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .falseValue secondIp lastAuxiliary
    have fourthStep : ArchitectureCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .falseReturn thirdIp false
    exact .succ (lift loaded .equalTest entry firstAuxiliary)
      (.succ (lift firstCode .falseBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))

/-- An observed XOR and observed XOR retain their independently chosen AF.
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
      simp only [builtinSiteLength] at branchFrame
      have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
        intro i bound
        simpa only [eqTail2,branchFrame.1,branchFrame.2] using firstCode i bound
      cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) with
      | false =>
        have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .truth secondIp third
          have thirdSame := same.trans (show RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .truth)
              (builtinSiteLength .truth) (eqTail2 firstAuxiliary st) = eqTail3 firstAuxiliary lastAuxiliary st from by
            simp only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength])
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
          simp only [builtinSiteLength] at thirdFrame
          have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by
            simpa [flag] using (eq_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := eq_tail_site_exact thirdCode .truthReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [eqTail4,flag,builtinSiteLength] using same⟩
      | true =>
        have secondIp : (eqTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
        cases tail with
        | succ third tail =>
          obtain ⟨lastAuxiliary,same⟩ := builtin_site_cases secondCode .falseValue secondIp third
          have thirdSame := same.trans (show RuntimeCore.execute lastAuxiliary (builtinSiteInstruction .falseValue)
              (builtinSiteLength .falseValue) (eqTail2 firstAuxiliary st) = eqTail3 firstAuxiliary lastAuxiliary st from by
            simp only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength])
          cases thirdSame
          have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary st)
          simp only [builtinSiteLength] at thirdFrame
          have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
            intro i bound
            simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
          have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by
            simpa [flag] using (eq_tail_ips firstAuxiliary lastAuxiliary entry).2.2
          cases tail with
          | succ fourth final =>
            cases final
            have same := eq_tail_site_exact thirdCode .falseReturn thirdIp (by decide) (by decide) (by decide) fourth
            exact ⟨firstAuxiliary,lastAuxiliary,by simpa [eqTail4,flag,builtinSiteLength] using same⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eq_tail_sign
#print axioms SectorLisp.X86.eq_tail_frame
#print axioms SectorLisp.X86.eq_tail_steps
#print axioms SectorLisp.X86.eq_tail_actual
