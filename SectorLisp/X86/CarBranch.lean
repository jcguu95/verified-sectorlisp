import SectorLisp.X86.BuiltinControlFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive CarBranchSite where
  | printCompare
  | printBranch
  | readCompare
  | readBranch
  | carCompare
  | carBranch
  deriving DecidableEq, Repr

def carBranchSite : CarBranchSite → BuiltinSite
  | .printCompare => .printCompare
  | .printBranch => .printBranch
  | .readCompare => .readCompare
  | .readBranch => .readBranch
  | .carCompare => .carCompare
  | .carBranch => .carBranch

private theorem car_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem car_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem car_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact car_ip_frame st _

private theorem car_branch_site_frame (site : CarBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (carBranchSite site)) 2 st) := by
  cases site <;> first | exact car_compare_frame st _ _ | exact car_branch_data_frame st _ _ _

def carBranch1 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .printCompare) 2 st

def carBranch2 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .printBranch) 2 (carBranch1 st)

def carBranch3 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .readCompare) 2 (carBranch2 st)

def carBranch4 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .readBranch) 2 (carBranch3 st)

def carBranch5 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .carCompare) 2 (carBranch4 st)

def carBranch6 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .carBranch) 2 (carBranch5 st)

private theorem car_branch_frame1 (st : State) : PairlisControlFrame st (carBranch1 st) :=
  car_branch_site_frame .printCompare st

private theorem car_branch_frame2 (st : State) : PairlisControlFrame st (carBranch2 st) :=
  builtin_control_frame_trans (car_branch_frame1 st) (car_branch_site_frame .printBranch (carBranch1 st))

private theorem car_branch_frame3 (st : State) : PairlisControlFrame st (carBranch3 st) :=
  builtin_control_frame_trans (car_branch_frame2 st) (car_branch_site_frame .readCompare (carBranch2 st))

private theorem car_branch_frame4 (st : State) : PairlisControlFrame st (carBranch4 st) :=
  builtin_control_frame_trans (car_branch_frame3 st) (car_branch_site_frame .readBranch (carBranch3 st))

private theorem car_branch_frame5 (st : State) : PairlisControlFrame st (carBranch5 st) :=
  builtin_control_frame_trans (car_branch_frame4 st) (car_branch_site_frame .carCompare (carBranch4 st))

private theorem car_branch_frame6 (st : State) : PairlisControlFrame st (carBranch6 st) :=
  builtin_control_frame_trans (car_branch_frame5 st) (car_branch_site_frame .carBranch (carBranch5 st))

/-- CMP AL28 and CMP AL23 fall through; CMP AL34 takes the true CAR branch.
No printer/reader result is assumed for the skipped branches. -/
theorem car_branch_ips {st : State} (word : st.regs .ax = 34) (entry : st.ip = 260) :
    (carBranch1 st).ip = 262 ∧
    (carBranch2 st).ip = 264 ∧
    (carBranch3 st).ip = 266 ∧
    (carBranch4 st).ip = 268 ∧
    (carBranch5 st).ip = 270 ∧
    (carBranch6 st).ip = 385 := by
  have zero1 : (carBranch1 st).flags.zero = false := by
    change ((readByteReg st .al-BitVec.ofNat 8 28) == 0) = false
    simp only [readByteReg,byteRegWord,byteRegHigh,word]
    decide
  have zero3 : (carBranch3 st).flags.zero = false := by
    change ((readByteReg (carBranch2 st) .al-BitVec.ofNat 8 23) == 0) = false
    have ax : (carBranch2 st).regs .ax = 34 := (congrFun (car_branch_frame2 st).registers .ax).trans word
    simp only [readByteReg,byteRegWord,byteRegHigh,ax]
    decide
  have zero5 : (carBranch5 st).flags.zero = true := by
    change ((readByteReg (carBranch4 st) .al-BitVec.ofNat 8 34) == 0) = true
    have ax : (carBranch4 st).regs .ax = 34 := (congrFun (car_branch_frame4 st).registers .ax).trans word
    simp only [readByteReg,byteRegWord,byteRegHigh,ax]
    decide
  have ip1 : (carBranch1 st).ip = 262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [entry] <;> simp [byteAluData,setIp] <;> decide
  have ip2 : (carBranch2 st).ip = 264 := by
    unfold carBranch2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero1,setIp]
    rw [ip1] <;> simp [byteAluData,setIp] <;> decide
  have ip3 : (carBranch3 st).ip = 266 := by
    unfold carBranch3
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip2] <;> simp [byteAluData,setIp] <;> decide
  have ip4 : (carBranch4 st).ip = 268 := by
    unfold carBranch4
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero3,setIp]
    rw [ip3] <;> simp [byteAluData,setIp] <;> decide
  have ip5 : (carBranch5 st).ip = 270 := by
    unfold carBranch5
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip4] <;> simp [byteAluData,setIp] <;> decide
  have ip6 : (carBranch6 st).ip = 385 := by
    unfold carBranch6
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero5,setIp]
    rw [ip5] <;> simp [byteAluData,setIp] <;> decide
  exact ⟨ip1,ip2,ip3,ip4,ip5,ip6⟩

/-- The six comparisons/branches retain all registers, actual caller bytes
and control flags; status flags are the real CMP outcomes. -/
theorem car_branch_frame (st : State) : PairlisControlFrame st (carBranch6 st) := car_branch_frame6 st

private theorem car_branch_code {st : State} (loaded : RuntimeCodeLoaded st) {out : State}
    (frame : PairlisControlFrame st out) : RuntimeCodeLoaded out := by
  intro i bounded
  simpa [frame.memory,frame.segments] using loaded i bounded

private theorem car_branch_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : CarBranchSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset (carBranchSite site))) (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction (carBranchSite site)) 2 st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded (carBranchSite site) entry actual
  have fixed := builtin_site_action_fixed (carBranchSite site) auxiliary st
    (by cases site <;> decide) (by cases site <;> decide) (by cases site <;> decide)
  have length : builtinSiteLength (carBranchSite site) = 2 := by cases site <;> rfl
  simpa [length] using same.trans fixed

/-- All observed six-step CAR branch prefixes have the exact same output. -/
theorem car_branch_steps {st : State} (word : st.regs .ax = 34) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    ArchitectureCore.Steps 6 st (carBranch6 st) ∧
    (∀ actual, ArchitectureCore.Steps 6 st actual → actual = carBranch6 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6⟩ := car_branch_ips word entry
  have code1 := car_branch_code loaded (car_branch_frame1 st)
  have code2 := car_branch_code loaded (car_branch_frame2 st)
  have code3 := car_branch_code loaded (car_branch_frame3 st)
  have code4 := car_branch_code loaded (car_branch_frame4 st)
  have code5 := car_branch_code loaded (car_branch_frame5 st)
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : CarBranchSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset (carBranchSite site)) → ArchitectureCore.Step before
        (RuntimeCore.execute false (builtinSiteInstruction (carBranchSite site)) 2 before) := by
    intro before code site ip
    have length : builtinSiteLength (carBranchSite site) = 2 := by cases site <;> rfl
    simpa [length] using ArchitectureCore.base_step_lift ⟨false,builtin_site_step code (carBranchSite site) ip false⟩
  refine ⟨(.succ (lift loaded .printCompare entry) (.succ (lift code1 .printBranch ip1) (.succ (lift code2 .readCompare ip2) (.succ (lift code3 .readBranch ip3) (.succ (lift code4 .carCompare ip4) (.succ (lift code5 .carBranch ip5) (.zero _))))))),?_⟩
  intro actual observed
  cases observed with
  | succ instruction1 tail =>
    have same := car_branch_exact loaded .printCompare entry instruction1
    cases same
    cases tail with
    | succ instruction2 tail =>
      have same := car_branch_exact code1 .printBranch ip1 instruction2
      cases same
      cases tail with
      | succ instruction3 tail =>
        have same := car_branch_exact code2 .readCompare ip2 instruction3
        cases same
        cases tail with
        | succ instruction4 tail =>
          have same := car_branch_exact code3 .readBranch ip3 instruction4
          cases same
          cases tail with
          | succ instruction5 tail =>
            have same := car_branch_exact code4 .carCompare ip4 instruction5
            cases same
            cases tail with
            | succ instruction6 tail =>
              cases tail
              have same := car_branch_exact code5 .carBranch ip5 instruction6
              exact same

end SectorLisp.X86

#print axioms SectorLisp.X86.car_branch_ips
#print axioms SectorLisp.X86.car_branch_frame
#print axioms SectorLisp.X86.car_branch_steps
