import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.BinaryBuiltinEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_binary_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_binary_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_binary_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact observed_binary_ip_frame st _

private theorem observed_binary_branch_site_frame (site : CdrBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st) := by
  cases site <;> first | exact observed_binary_compare_frame st _ _ | exact observed_binary_branch_data_frame st _ _ _

















private theorem observed_binary_branch_frame1 (st : State) : PairlisControlFrame st (cdrBranch1 st) :=
  observed_binary_branch_site_frame .printCompare st

private theorem observed_binary_branch_frame2 (st : State) : PairlisControlFrame st (cdrBranch2 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame1 st) (observed_binary_branch_site_frame .printBranch (cdrBranch1 st))

private theorem observed_binary_branch_frame3 (st : State) : PairlisControlFrame st (cdrBranch3 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame2 st) (observed_binary_branch_site_frame .readCompare (cdrBranch2 st))

private theorem observed_binary_branch_frame4 (st : State) : PairlisControlFrame st (cdrBranch4 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame3 st) (observed_binary_branch_site_frame .readBranch (cdrBranch3 st))

private theorem observed_binary_branch_frame5 (st : State) : PairlisControlFrame st (cdrBranch5 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame4 st) (observed_binary_branch_site_frame .carCompare (cdrBranch4 st))

private theorem observed_binary_branch_frame6 (st : State) : PairlisControlFrame st (cdrBranch6 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame5 st) (observed_binary_branch_site_frame .carBranch (cdrBranch5 st))

private theorem observed_binary_branch_frame7 (st : State) : PairlisControlFrame st (cdrBranch7 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame6 st) (observed_binary_branch_site_frame .consCompare (cdrBranch6 st))

private theorem observed_binary_branch_frame8 (st : State) : PairlisControlFrame st (cdrBranch8 st) :=
  builtin_control_frame_trans (observed_binary_branch_frame7 st) (observed_binary_branch_site_frame .cdrBranch (cdrBranch7 st))


private theorem observed_binary_code {before out : State} (code : RuntimeCodeLoaded before)
    (frame : PairlisControlFrame before out) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [frame.memory,frame.segments] using code index inside

private theorem observed_binary_runtime_code {before : State} (code : RuntimeCodeLoaded before)
    (site : BuiltinSite) (auxiliary : Bool) :
    RuntimeCodeLoaded (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
  have frame := builtin_site_memory_frame site auxiliary before
  intro index inside
  simpa only [frame.1,frame.2] using code index inside

private theorem observed_binary_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

private theorem observed_binary_argument_ips {st : State} (entry : st.ip = 276) :
    (binaryArgs1 st).ip = 278 ∧ (binaryArgs2 st).ip = 279 ∧
    (binaryArgs3 st).ip = (if st.flags.zero then 240 else 281) := by
  have first : (binaryArgs1 st).ip = 278 := by
    simp [binaryArgs1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp,entry]
  have second : (binaryArgs2 st).ip = 279 := by
    simp only [binaryArgs2,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,setIp]
    rw [first] <;> decide
  refine ⟨first,second,?_⟩
  unfold binaryArgs3
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
  have zero : (binaryArgs2 st).flags.zero = st.flags.zero := rfl
  simp only [zero,setIp]
  rw [second]
  by_cases flag : st.flags.zero = true <;> simp [flag,setIp] <;> decide

/-- Eight actual CMP/branch instructions for the entire binary primitive
range42..49. Each fixed step is decoded from pinned bytes. -/
theorem observed_binary_branch_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCore.Steps 8 before (cdrBranch8 before) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := binary_builtin_ips word lower upper entry
  have code1 : RuntimeCodeLoaded (cdrBranch1 before) := observed_binary_runtime_code code .printCompare false
  have code2 : RuntimeCodeLoaded (cdrBranch2 before) := observed_binary_runtime_code code1 .printBranch false
  have code3 : RuntimeCodeLoaded (cdrBranch3 before) := observed_binary_runtime_code code2 .readCompare false
  have code4 : RuntimeCodeLoaded (cdrBranch4 before) := observed_binary_runtime_code code3 .readBranch false
  have code5 : RuntimeCodeLoaded (cdrBranch5 before) := observed_binary_runtime_code code4 .carCompare false
  have code6 : RuntimeCodeLoaded (cdrBranch6 before) := observed_binary_runtime_code code5 .carBranch false
  have code7 : RuntimeCodeLoaded (cdrBranch7 before) := observed_binary_runtime_code code6 .consCompare false
  exact (.succ ⟨false,builtin_site_step code .printCompare entry false⟩ (.succ ⟨false,builtin_site_step code1 .printBranch ip1 false⟩ (.succ ⟨false,builtin_site_step code2 .readCompare ip2 false⟩ (.succ ⟨false,builtin_site_step code3 .readBranch ip3 false⟩ (.succ ⟨false,builtin_site_step code4 .carCompare ip4 false⟩ (.succ ⟨false,builtin_site_step code5 .carBranch ip5 false⟩ (.succ ⟨false,builtin_site_step code6 .consCompare ip6 false⟩ (.succ ⟨false,builtin_site_step code7 .cdrBranch ip7 false⟩ (.zero _)))))))))

/-- The real binary comparison prefix retains the same first-stop tail
and its world/events. All intermediate stack ceilings and code follow from
readonly frames; CMP AL42 supplies the ZF for the following argument prefix. -/
theorem binary_builtin_bounded_until {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=8+remaining ∧
      BiosExecutionUntil halt remaining (cdrBranch8 before) actual world after events ∧
      RuntimeCodeLoaded (cdrBranch8 before) ∧ PairlisControlFrame before (cdrBranch8 before) ∧
      (cdrBranch8 before).ip=276 := by
  have ips := binary_builtin_ips word lower upper entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .printCompare entry
    (excluded _ bounded) (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (cdrBranch1 before) actual world after events at tail1
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame1 before)) .printBranch ips.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame1 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt count2 (cdrBranch2 before) actual world after events at tail2
  obtain ⟨count3,cost3,tail3⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame2 before)) .readCompare ips.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame2 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail2
  change BiosExecutionUntil halt count3 (cdrBranch3 before) actual world after events at tail3
  obtain ⟨count4,cost4,tail4⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame3 before)) .readBranch ips.2.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame3 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail3
  change BiosExecutionUntil halt count4 (cdrBranch4 before) actual world after events at tail4
  obtain ⟨count5,cost5,tail5⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame4 before)) .carCompare ips.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame4 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail4
  change BiosExecutionUntil halt count5 (cdrBranch5 before) actual world after events at tail5
  obtain ⟨count6,cost6,tail6⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame5 before)) .carBranch ips.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame5 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail5
  change BiosExecutionUntil halt count6 (cdrBranch6 before) actual world after events at tail6
  obtain ⟨count7,cost7,tail7⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame6 before)) .consCompare ips.2.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame6 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail6
  change BiosExecutionUntil halt count7 (cdrBranch7 before) actual world after events at tail7
  obtain ⟨count8,cost8,tail8⟩ := builtin_fixed_until_cpu_head (observed_binary_code code (observed_binary_branch_frame7 before)) .cdrBranch ips.2.2.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_binary_branch_frame7 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail7
  change BiosExecutionUntil halt count8 (cdrBranch8 before) actual world after events at tail8
  have frame := binary_builtin_frame before
  exact ⟨count8,by omega,tail8,observed_binary_code code frame,frame,ips.2.2.2.2.2.2.2⟩

/-- MOV276/LODSW278/JE279 execute three actual CPU instructions. LODSW
may advance SI in either direction; SP, memory and CMP flags remain intact. -/
theorem observed_binary_arguments_runtime {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=276) : RuntimeCore.Steps 3 before (binaryArgs3 before) := by
  have code1 : RuntimeCodeLoaded (binaryArgs1 before) := code
  have code2 : RuntimeCodeLoaded (binaryArgs2 before) := code
  have ips := observed_binary_argument_ips entry
  exact .succ ⟨false,builtin_site_step code .tail entry false⟩
    (.succ ⟨false,builtin_site_step code1 .second ips.1 false⟩
      (.succ ⟨false,builtin_site_step code2 .consBranch ips.2.1 false⟩ (.zero _)))

/-- Three actual argument CPU heads retain the original first-stop remainder.
No selected operand or successful callee return replaces the actual loads. -/
theorem binary_arguments_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=276)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (binaryArgs3 before) actual world after events ∧
      RuntimeCodeLoaded (binaryArgs3 before) ∧ BinaryArgumentFrame before (binaryArgs3 before) ∧
      (binaryArgs3 before).ip=(if before.flags.zero then 240 else 281) := by
  have ips := observed_binary_argument_ips entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .tail entry
    (excluded _ bounded) (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (binaryArgs1 before) actual world after events at tail1
  have code1 : RuntimeCodeLoaded (binaryArgs1 before) := code
  have sp1 : (binaryArgs1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head code1 .second ips.1
    (excluded _ (by simpa only [sp1] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt count2 (binaryArgs2 before) actual world after events at tail2
  have code2 : RuntimeCodeLoaded (binaryArgs2 before) := code
  have sp2 : (binaryArgs2 before).regs .sp=before.regs .sp := rfl
  obtain ⟨remaining,cost3,tail3⟩ := builtin_fixed_until_cpu_head code2 .consBranch ips.2.1
    (excluded _ (by simpa only [sp2] using bounded)) (by decide) (by decide) (by decide) tail2
  change BiosExecutionUntil halt remaining (binaryArgs3 before) actual world after events at tail3
  have frame := binary_arguments_frame before
  have code3 : RuntimeCodeLoaded (binaryArgs3 before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨remaining,by omega,tail3,code3,frame,ips.2.2⟩

/-- Independent finite eleven-step binary prefix combines the eight real
comparisons with three actual argument instructions for every interval tag. -/
theorem observed_binary_builtin_entry_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCore.Steps 11 before (binaryBuiltinEntryRun before) := by
  have frame := binary_builtin_frame before
  have tailCode := observed_binary_code code frame
  have tailIp := (binary_builtin_ips word lower upper entry).2.2.2.2.2.2.2
  exact observed_binary_runtime_append (observed_binary_branch_runtime word lower upper code entry)
    (observed_binary_arguments_runtime tailCode tailIp)

/-- Independent control facts for the decoded binary prefix: its code and
SP are preserved, and the original CMP tag derives its CONS/EQ destination. -/
theorem binary_builtin_entry_control {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCodeLoaded (binaryBuiltinEntryRun before) ∧
      (binaryBuiltinEntryRun before).regs .sp=before.regs .sp ∧
      (binaryBuiltinEntryRun before).ip=(if symbol=42 then 240 else 281) := by
  have branchFrame := binary_builtin_frame before
  have argumentFrame := binary_arguments_frame (cdrBranch8 before)
  have outCode : RuntimeCodeLoaded (binaryBuiltinEntryRun before) := by
    intro index inside
    simpa only [binaryBuiltinEntryRun,argumentFrame.memory,argumentFrame.segments,branchFrame.memory,branchFrame.segments]
      using code index inside
  have sp : (binaryBuiltinEntryRun before).regs .sp=before.regs .sp :=
    (argumentFrame.registers .sp (by decide) (by decide)).trans (congrFun branchFrame.registers .sp)
  have argumentIp := (binary_builtin_ips word lower upper entry).2.2.2.2.2.2.2
  have ip := (observed_binary_argument_ips argumentIp).2.2
  rw [binary_builtin_zero word lower upper] at ip
  exact ⟨outCode,sp,by simpa only [binaryBuiltinEntryRun] using ip⟩

/-- Same observed eleven-step prefix carries its operational remainder and
actual CMP ZF into CONS240 or EQ281. Its SP remains the original caller SP.
The destination is derived from the encoded tag rather than a callee oracle. -/
theorem binary_builtin_entry_bounded_until {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=11+remaining ∧
      BiosExecutionUntil halt remaining (binaryBuiltinEntryRun before) actual world after events ∧
      RuntimeCodeLoaded (binaryBuiltinEntryRun before) ∧
      (binaryBuiltinEntryRun before).regs .sp=before.regs .sp ∧
      (binaryBuiltinEntryRun before).ip=(if symbol=42 then 240 else 281) := by
  obtain ⟨argumentCount,branchCost,branchTail,argumentCode,branchFrame,argumentIp⟩ :=
    binary_builtin_bounded_until word lower upper code entry bounded excluded observed
  have argumentSp := congrFun branchFrame.registers .sp
  obtain ⟨remaining,argumentCost,tail,tailCode,argumentFrame,tailIp⟩ :=
    binary_arguments_bounded_until argumentCode argumentIp
      (by simpa only [argumentSp] using bounded) excluded branchTail
  have sp : (binaryBuiltinEntryRun before).regs .sp=before.regs .sp :=
    (argumentFrame.registers .sp (by decide) (by decide)).trans argumentSp
  have ip : (binaryBuiltinEntryRun before).ip=(if symbol=42 then 240 else 281) := by
    rw [binary_builtin_zero word lower upper] at tailIp
    simpa only [binaryBuiltinEntryRun] using tailIp
  exact ⟨remaining,by omega,tail,tailCode,sp,ip⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.observed_binary_branch_runtime
#print axioms SectorLisp.X86.binary_builtin_bounded_until
#print axioms SectorLisp.X86.observed_binary_arguments_runtime
#print axioms SectorLisp.X86.binary_arguments_bounded_until
#print axioms SectorLisp.X86.observed_binary_builtin_entry_runtime
#print axioms SectorLisp.X86.binary_builtin_entry_bounded_until

#print axioms SectorLisp.X86.binary_builtin_entry_control
