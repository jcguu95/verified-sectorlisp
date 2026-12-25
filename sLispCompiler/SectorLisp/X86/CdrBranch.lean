import SectorLisp.X86.BuiltinControlFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive CdrBranchSite where
  | printCompare
  | printBranch
  | readCompare
  | readBranch
  | carCompare
  | carBranch
  | consCompare
  | cdrBranch
  deriving DecidableEq, Repr

def cdrBranchSite : CdrBranchSite → BuiltinSite
  | .printCompare => .printCompare
  | .printBranch => .printBranch
  | .readCompare => .readCompare
  | .readBranch => .readBranch
  | .carCompare => .carCompare
  | .carBranch => .carBranch
  | .consCompare => .consCompare
  | .cdrBranch => .cdrBranch

private theorem cdr_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem cdr_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem cdr_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact cdr_ip_frame st _

private theorem cdr_branch_site_frame (site : CdrBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st) := by
  cases site <;> first | exact cdr_compare_frame st _ _ | exact cdr_branch_data_frame st _ _ _

def cdrBranch1 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .printCompare) 2 st

def cdrBranch2 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .printBranch) 2 (cdrBranch1 st)

def cdrBranch3 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .readCompare) 2 (cdrBranch2 st)

def cdrBranch4 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .readBranch) 2 (cdrBranch3 st)

def cdrBranch5 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .carCompare) 2 (cdrBranch4 st)

def cdrBranch6 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .carBranch) 2 (cdrBranch5 st)

def cdrBranch7 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .consCompare) 2 (cdrBranch6 st)

def cdrBranch8 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .cdrBranch) 2 (cdrBranch7 st)

private theorem cdr_branch_frame1 (st : State) : PairlisControlFrame st (cdrBranch1 st) :=
  cdr_branch_site_frame .printCompare st

private theorem cdr_branch_frame2 (st : State) : PairlisControlFrame st (cdrBranch2 st) :=
  builtin_control_frame_trans (cdr_branch_frame1 st) (cdr_branch_site_frame .printBranch (cdrBranch1 st))

private theorem cdr_branch_frame3 (st : State) : PairlisControlFrame st (cdrBranch3 st) :=
  builtin_control_frame_trans (cdr_branch_frame2 st) (cdr_branch_site_frame .readCompare (cdrBranch2 st))

private theorem cdr_branch_frame4 (st : State) : PairlisControlFrame st (cdrBranch4 st) :=
  builtin_control_frame_trans (cdr_branch_frame3 st) (cdr_branch_site_frame .readBranch (cdrBranch3 st))

private theorem cdr_branch_frame5 (st : State) : PairlisControlFrame st (cdrBranch5 st) :=
  builtin_control_frame_trans (cdr_branch_frame4 st) (cdr_branch_site_frame .carCompare (cdrBranch4 st))

private theorem cdr_branch_frame6 (st : State) : PairlisControlFrame st (cdrBranch6 st) :=
  builtin_control_frame_trans (cdr_branch_frame5 st) (cdr_branch_site_frame .carBranch (cdrBranch5 st))

private theorem cdr_branch_frame7 (st : State) : PairlisControlFrame st (cdrBranch7 st) :=
  builtin_control_frame_trans (cdr_branch_frame6 st) (cdr_branch_site_frame .consCompare (cdrBranch6 st))

private theorem cdr_branch_frame8 (st : State) : PairlisControlFrame st (cdrBranch8 st) :=
  builtin_control_frame_trans (cdr_branch_frame7 st) (cdr_branch_site_frame .cdrBranch (cdrBranch7 st))

/-- Byte subtraction zero reflects actual byte identity. -/
theorem builtin_byte_subtract_zero_false {word constant : Byte} (different : word ≠ constant) :
    ((word-constant) == 0) = false := by
  cases flag : ((word-constant) == 0) with
  | false => rfl
  | true =>
    have zero : word-constant=0 := beq_iff_eq.mp flag
    have number := congrArg BitVec.toNat zero
    have wordBound := word.isLt
    have constantBound := constant.isLt
    simp only [BitVec.toNat_sub,show (0 : Byte).toNat=0 from by decide] at number
    have equal : word=constant := BitVec.eq_of_toNat_eq (by omega)
    exact False.elim (different equal)

private theorem cdr_branch_al {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (bound : symbol < 256) : readByteReg st .al = BitVec.ofNat 8 symbol := by
  have wordBound : symbol<65536 := by omega
  simp [readByteReg,byteRegWord,byteRegHigh,word,encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt wordBound]

/-- Exactly the CDR interval is used, including noncanonical low-symbol tags.
PRINT/READ/CAR comparisons fall through and CMP AL42 supplies the taken JB. -/
theorem cdr_branch_ips {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (low : symbol<42) (notPrint : symbol ≠ 28) (notRead : symbol ≠ 23) (notCar : symbol ≠ 34)
    (entry : st.ip = 260) :
    (cdrBranch1 st).ip = 262 ∧
    (cdrBranch2 st).ip = 264 ∧
    (cdrBranch3 st).ip = 266 ∧
    (cdrBranch4 st).ip = 268 ∧
    (cdrBranch5 st).ip = 270 ∧
    (cdrBranch6 st).ip = 272 ∧
    (cdrBranch7 st).ip = 274 ∧
    (cdrBranch8 st).ip = 384 := by
  have symbolBound : symbol<256 := by omega
  have zero1 : (cdrBranch1 st).flags.zero = false := by
    change ((readByteReg st .al-BitVec.ofNat 8 28) == 0) = false
    rw [cdr_branch_al word symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notPrint number
  have zero3 : (cdrBranch3 st).flags.zero = false := by
    change ((readByteReg (cdrBranch2 st) .al-BitVec.ofNat 8 23) == 0) = false
    have ax : (cdrBranch2 st).regs .ax = encodePtr (.atom symbol) := (congrFun (cdr_branch_frame2 st).registers .ax).trans word
    rw [cdr_branch_al ax symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notRead number
  have zero5 : (cdrBranch5 st).flags.zero = false := by
    change ((readByteReg (cdrBranch4 st) .al-BitVec.ofNat 8 34) == 0) = false
    have ax : (cdrBranch4 st).regs .ax = encodePtr (.atom symbol) := (congrFun (cdr_branch_frame4 st).registers .ax).trans word
    rw [cdr_branch_al ax symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notCar number
  have carry7 : (cdrBranch7 st).flags.carry = true := by
    change decide ((readByteReg (cdrBranch6 st) .al).toNat < (BitVec.ofNat 8 42).toNat) = true
    have ax : (cdrBranch6 st).regs .ax = encodePtr (.atom symbol) := (congrFun (cdr_branch_frame6 st).registers .ax).trans word
    rw [cdr_branch_al ax symbolBound]
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound,low]
  have ip1 : (cdrBranch1 st).ip = 262 := by
    unfold cdrBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [entry] <;> simp [byteAluData,setIp] <;> decide
  have ip2 : (cdrBranch2 st).ip = 264 := by
    unfold cdrBranch2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero1,setIp]
    rw [ip1] <;> simp [byteAluData,setIp] <;> decide
  have ip3 : (cdrBranch3 st).ip = 266 := by
    unfold cdrBranch3
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip2] <;> simp [byteAluData,setIp] <;> decide
  have ip4 : (cdrBranch4 st).ip = 268 := by
    unfold cdrBranch4
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero3,setIp]
    rw [ip3] <;> simp [byteAluData,setIp] <;> decide
  have ip5 : (cdrBranch5 st).ip = 270 := by
    unfold cdrBranch5
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip4] <;> simp [byteAluData,setIp] <;> decide
  have ip6 : (cdrBranch6 st).ip = 272 := by
    unfold cdrBranch6
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,zero5,setIp]
    rw [ip5] <;> simp [byteAluData,setIp] <;> decide
  have ip7 : (cdrBranch7 st).ip = 274 := by
    unfold cdrBranch7
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setIp]
    rw [ip6] <;> simp [byteAluData,setIp] <;> decide
  have ip8 : (cdrBranch8 st).ip = 384 := by
    unfold cdrBranch8
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,carry7,setIp]
    rw [ip7] <;> simp [byteAluData,setIp] <;> decide
  exact ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩

/-- The eight comparisons/branches retain all registers, actual caller bytes
and control flags; status flags are the real CMP outcomes. -/
theorem cdr_branch_frame (st : State) : PairlisControlFrame st (cdrBranch8 st) := cdr_branch_frame8 st

private theorem cdr_branch_code {st : State} (loaded : RuntimeCodeLoaded st) {out : State}
    (frame : PairlisControlFrame st out) : RuntimeCodeLoaded out := by
  intro i bounded
  simpa [frame.memory,frame.segments] using loaded i bounded

private theorem cdr_branch_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : CdrBranchSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset (cdrBranchSite site))) (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded (cdrBranchSite site) entry actual
  have fixed := builtin_site_action_fixed (cdrBranchSite site) auxiliary st
    (by cases site <;> decide) (by cases site <;> decide) (by cases site <;> decide)
  have length : builtinSiteLength (cdrBranchSite site) = 2 := by cases site <;> rfl
  simpa [length] using same.trans fixed

/-- All observed eight-step CDR branch prefixes have the exact same output. -/
theorem cdr_branch_steps {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (low : symbol<42) (notPrint : symbol ≠ 28) (notRead : symbol ≠ 23) (notCar : symbol ≠ 34)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    ArchitectureCore.Steps 8 st (cdrBranch8 st) ∧
    (∀ actual, ArchitectureCore.Steps 8 st actual → actual = cdrBranch8 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := cdr_branch_ips word low notPrint notRead notCar entry
  have code1 := cdr_branch_code loaded (cdr_branch_frame1 st)
  have code2 := cdr_branch_code loaded (cdr_branch_frame2 st)
  have code3 := cdr_branch_code loaded (cdr_branch_frame3 st)
  have code4 := cdr_branch_code loaded (cdr_branch_frame4 st)
  have code5 := cdr_branch_code loaded (cdr_branch_frame5 st)
  have code6 := cdr_branch_code loaded (cdr_branch_frame6 st)
  have code7 := cdr_branch_code loaded (cdr_branch_frame7 st)
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : CdrBranchSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset (cdrBranchSite site)) → ArchitectureCore.Step before
        (RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 before) := by
    intro before code site ip
    have length : builtinSiteLength (cdrBranchSite site) = 2 := by cases site <;> rfl
    simpa [length] using ArchitectureCore.base_step_lift ⟨false,builtin_site_step code (cdrBranchSite site) ip false⟩
  refine ⟨(.succ (lift loaded .printCompare entry) (.succ (lift code1 .printBranch ip1) (.succ (lift code2 .readCompare ip2) (.succ (lift code3 .readBranch ip3) (.succ (lift code4 .carCompare ip4) (.succ (lift code5 .carBranch ip5) (.succ (lift code6 .consCompare ip6) (.succ (lift code7 .cdrBranch ip7) (.zero _))))))))),?_⟩
  intro actual observed
  cases observed with
  | succ instruction1 tail =>
    have same := cdr_branch_exact loaded .printCompare entry instruction1
    cases same
    cases tail with
    | succ instruction2 tail =>
      have same := cdr_branch_exact code1 .printBranch ip1 instruction2
      cases same
      cases tail with
      | succ instruction3 tail =>
        have same := cdr_branch_exact code2 .readCompare ip2 instruction3
        cases same
        cases tail with
        | succ instruction4 tail =>
          have same := cdr_branch_exact code3 .readBranch ip3 instruction4
          cases same
          cases tail with
          | succ instruction5 tail =>
            have same := cdr_branch_exact code4 .carCompare ip4 instruction5
            cases same
            cases tail with
            | succ instruction6 tail =>
              have same := cdr_branch_exact code5 .carBranch ip5 instruction6
              cases same
              cases tail with
              | succ instruction7 tail =>
                have same := cdr_branch_exact code6 .consCompare ip6 instruction7
                cases same
                cases tail with
                | succ instruction8 tail =>
                  cases tail
                  have same := cdr_branch_exact code7 .cdrBranch ip7 instruction8
                  exact same

/-- This is exactly the interval selected by the assembly semantic dispatch,
not an extra restriction to the canonical CDR symbol. -/
theorem builtin_cdr_kind_bounds {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol = .cdr) :
    symbol<42 ∧ symbol ≠ 28 ∧ symbol ≠ 23 ∧ symbol ≠ 34 := by
  by_cases above : 50<symbol
  · simp [AssemblyLisp.builtinKind,above] at kind
  by_cases atom : symbol=50
  · simp [AssemblyLisp.builtinKind,above,atom] at kind
  by_cases print : symbol=28
  · simp [AssemblyLisp.builtinKind,above,atom,print] at kind
  by_cases read : symbol=23
  · simp [AssemblyLisp.builtinKind,above,atom,print,read] at kind
  by_cases car : symbol=34
  · simp [AssemblyLisp.builtinKind,above,atom,print,read,car] at kind
  by_cases low : symbol<42
  · exact ⟨low,print,read,car⟩
  by_cases cons : symbol=42 <;>
    simp [AssemblyLisp.builtinKind,above,atom,print,read,car,low,cons] at kind

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_byte_subtract_zero_false
#print axioms SectorLisp.X86.cdr_branch_ips
#print axioms SectorLisp.X86.cdr_branch_frame
#print axioms SectorLisp.X86.cdr_branch_steps

#print axioms SectorLisp.X86.builtin_cdr_kind_bounds
