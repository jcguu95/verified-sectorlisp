import SectorLisp.X86.CdrBranch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem binary_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem binary_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem binary_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact binary_ip_frame st _

private theorem binary_builtin_site_frame (site : CdrBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st) := by
  cases site <;> first | exact binary_compare_frame st _ _ | exact binary_branch_data_frame st _ _ _

private theorem binary_builtin_frame1 (st : State) : PairlisControlFrame st (cdrBranch1 st) :=
  binary_builtin_site_frame .printCompare st

private theorem binary_builtin_frame2 (st : State) : PairlisControlFrame st (cdrBranch2 st) :=
  builtin_control_frame_trans (binary_builtin_frame1 st) (binary_builtin_site_frame .printBranch (cdrBranch1 st))

private theorem binary_builtin_frame3 (st : State) : PairlisControlFrame st (cdrBranch3 st) :=
  builtin_control_frame_trans (binary_builtin_frame2 st) (binary_builtin_site_frame .readCompare (cdrBranch2 st))

private theorem binary_builtin_frame4 (st : State) : PairlisControlFrame st (cdrBranch4 st) :=
  builtin_control_frame_trans (binary_builtin_frame3 st) (binary_builtin_site_frame .readBranch (cdrBranch3 st))

private theorem binary_builtin_frame5 (st : State) : PairlisControlFrame st (cdrBranch5 st) :=
  builtin_control_frame_trans (binary_builtin_frame4 st) (binary_builtin_site_frame .carCompare (cdrBranch4 st))

private theorem binary_builtin_frame6 (st : State) : PairlisControlFrame st (cdrBranch6 st) :=
  builtin_control_frame_trans (binary_builtin_frame5 st) (binary_builtin_site_frame .carBranch (cdrBranch5 st))

private theorem binary_builtin_frame7 (st : State) : PairlisControlFrame st (cdrBranch7 st) :=
  builtin_control_frame_trans (binary_builtin_frame6 st) (binary_builtin_site_frame .consCompare (cdrBranch6 st))

private theorem binary_builtin_frame8 (st : State) : PairlisControlFrame st (cdrBranch8 st) :=
  builtin_control_frame_trans (binary_builtin_frame7 st) (binary_builtin_site_frame .cdrBranch (cdrBranch7 st))

private theorem binary_builtin_al {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (bound : symbol < 256) : readByteReg st .al = BitVec.ofNat 8 symbol := by
  have wordBound : symbol<65536 := by omega
  simp [readByteReg,byteRegWord,byteRegHigh,word,encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt wordBound]

/-- The actual CONS/EQ interval falls through PRINT/READ/CAR and the JB
following CMP AL42. That CMP supplies the ZF reused by the argument prefix. -/
theorem binary_builtin_ips {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (lower : 42≤symbol) (upper : symbol<50)
    (entry : st.ip = 260) :
    (cdrBranch1 st).ip = 262 ∧
    (cdrBranch2 st).ip = 264 ∧
    (cdrBranch3 st).ip = 266 ∧
    (cdrBranch4 st).ip = 268 ∧
    (cdrBranch5 st).ip = 270 ∧
    (cdrBranch6 st).ip = 272 ∧
    (cdrBranch7 st).ip = 274 ∧
    (cdrBranch8 st).ip = 276 := by
  have symbolBound : symbol<256 := by omega
  have notPrint : symbol ≠ 28 := by omega
  have notRead : symbol ≠ 23 := by omega
  have notCar : symbol ≠ 34 := by omega
  have zero1 : (cdrBranch1 st).flags.zero = false := by
    change ((readByteReg st .al-BitVec.ofNat 8 28) == 0) = false
    rw [binary_builtin_al word symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notPrint number
  have zero3 : (cdrBranch3 st).flags.zero = false := by
    change ((readByteReg (cdrBranch2 st) .al-BitVec.ofNat 8 23) == 0) = false
    have ax : (cdrBranch2 st).regs .ax = encodePtr (.atom symbol) := (congrFun (binary_builtin_frame2 st).registers .ax).trans word
    rw [binary_builtin_al ax symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notRead number
  have zero5 : (cdrBranch5 st).flags.zero = false := by
    change ((readByteReg (cdrBranch4 st) .al-BitVec.ofNat 8 34) == 0) = false
    have ax : (cdrBranch4 st).regs .ax = encodePtr (.atom symbol) := (congrFun (binary_builtin_frame4 st).registers .ax).trans word
    rw [binary_builtin_al ax symbolBound]
    apply builtin_byte_subtract_zero_false
    intro equal
    have number := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
    exact notCar number
  have carry7 : (cdrBranch7 st).flags.carry = false := by
    change decide ((readByteReg (cdrBranch6 st) .al).toNat < (BitVec.ofNat 8 42).toNat) = false
    have ax : (cdrBranch6 st).regs .ax = encodePtr (.atom symbol) := (congrFun (binary_builtin_frame6 st).registers .ax).trans word
    rw [binary_builtin_al ax symbolBound]
    have notBelow : ¬ symbol<42 := by omega
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound,notBelow]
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
  have ip8 : (cdrBranch8 st).ip = 276 := by
    unfold cdrBranch8
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,carry7,setIp]
    rw [ip7] <;> simp [byteAluData,setIp] <;> decide
  exact ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩

/-- The eight comparisons/branches retain all registers, actual caller bytes
and control flags; status flags are the real CMP outcomes. -/
theorem binary_builtin_frame (st : State) : PairlisControlFrame st (cdrBranch8 st) := binary_builtin_frame8 st

private theorem binary_builtin_code {st : State} (loaded : RuntimeCodeLoaded st) {out : State}
    (frame : PairlisControlFrame st out) : RuntimeCodeLoaded out := by
  intro i bounded
  simpa [frame.memory,frame.segments] using loaded i bounded

private theorem binary_builtin_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : CdrBranchSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset (cdrBranchSite site))) (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded (cdrBranchSite site) entry actual
  have fixed := builtin_site_action_fixed (cdrBranchSite site) auxiliary st
    (by cases site <;> decide) (by cases site <;> decide) (by cases site <;> decide)
  have length : builtinSiteLength (cdrBranchSite site) = 2 := by cases site <;> rfl
  simpa [length] using same.trans fixed

/-- All observed eight-step CONS/EQ branch prefixes have the exact same output. -/
theorem binary_builtin_steps {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (lower : 42≤symbol) (upper : symbol<50)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    ArchitectureCore.Steps 8 st (cdrBranch8 st) ∧
    (∀ actual, ArchitectureCore.Steps 8 st actual → actual = cdrBranch8 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := binary_builtin_ips word lower upper entry
  have code1 := binary_builtin_code loaded (binary_builtin_frame1 st)
  have code2 := binary_builtin_code loaded (binary_builtin_frame2 st)
  have code3 := binary_builtin_code loaded (binary_builtin_frame3 st)
  have code4 := binary_builtin_code loaded (binary_builtin_frame4 st)
  have code5 := binary_builtin_code loaded (binary_builtin_frame5 st)
  have code6 := binary_builtin_code loaded (binary_builtin_frame6 st)
  have code7 := binary_builtin_code loaded (binary_builtin_frame7 st)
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
    have same := binary_builtin_exact loaded .printCompare entry instruction1
    cases same
    cases tail with
    | succ instruction2 tail =>
      have same := binary_builtin_exact code1 .printBranch ip1 instruction2
      cases same
      cases tail with
      | succ instruction3 tail =>
        have same := binary_builtin_exact code2 .readCompare ip2 instruction3
        cases same
        cases tail with
        | succ instruction4 tail =>
          have same := binary_builtin_exact code3 .readBranch ip3 instruction4
          cases same
          cases tail with
          | succ instruction5 tail =>
            have same := binary_builtin_exact code4 .carCompare ip4 instruction5
            cases same
            cases tail with
            | succ instruction6 tail =>
              have same := binary_builtin_exact code5 .carBranch ip5 instruction6
              cases same
              cases tail with
              | succ instruction7 tail =>
                have same := binary_builtin_exact code6 .consCompare ip6 instruction7
                cases same
                cases tail with
                | succ instruction8 tail =>
                  cases tail
                  have same := binary_builtin_exact code7 .cdrBranch ip7 instruction8
                  exact same

/-- The fixed semantic dispatcher supplies exactly the binary builtin range;
noncanonical EQ tags43..49 retain their actual behavior. -/
theorem builtin_binary_kind_bounds {symbol : Nat}
    (kind : AssemblyLisp.builtinKind symbol = .eq ∨ AssemblyLisp.builtinKind symbol = .cons) :
    42≤symbol ∧ symbol<50 := by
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
  · simp [AssemblyLisp.builtinKind,above,atom,print,read,car,low] at kind
  exact ⟨by omega,by omega⟩

/-- The actual CMP AL42 ZF survives JB274, selecting CONS only for tag42. -/
theorem binary_builtin_zero {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50) :
    (cdrBranch8 st).flags.zero = decide (symbol=42) := by
  have symbolBound : symbol<256 := by omega
  have ax : (cdrBranch6 st).regs .ax = encodePtr (.atom symbol) :=
    (congrFun (binary_builtin_frame6 st).registers .ax).trans word
  have zero7 : (cdrBranch7 st).flags.zero = decide (symbol=42) := by
    change ((readByteReg (cdrBranch6 st) .al-BitVec.ofNat 8 42) == 0) = _
    rw [binary_builtin_al ax symbolBound]
    by_cases equal : symbol=42
    · subst symbol
      decide
    · have different : BitVec.ofNat 8 symbol ≠ BitVec.ofNat 8 42 := by
        intro same
        have number := congrArg BitVec.toNat same
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
        exact equal number
      rw [builtin_byte_subtract_zero_false different]
      simp [equal]
  unfold cdrBranch8
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> exact zero7

end SectorLisp.X86

#print axioms SectorLisp.X86.binary_builtin_ips
#print axioms SectorLisp.X86.binary_builtin_frame
#print axioms SectorLisp.X86.binary_builtin_steps


#print axioms SectorLisp.X86.builtin_binary_kind_bounds
#print axioms SectorLisp.X86.binary_builtin_zero
