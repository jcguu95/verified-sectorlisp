import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.CdrBuiltinTail
import SectorLisp.X86.EvalQuoteObservedFirstReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_cdr_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_cdr_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_cdr_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact observed_cdr_ip_frame st _

private theorem observed_cdr_branch_site_frame (site : CdrBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (cdrBranchSite site)) 2 st) := by
  cases site <;> first | exact observed_cdr_compare_frame st _ _ | exact observed_cdr_branch_data_frame st _ _ _

















private theorem observed_cdr_branch_frame1 (st : State) : PairlisControlFrame st (cdrBranch1 st) :=
  observed_cdr_branch_site_frame .printCompare st

private theorem observed_cdr_branch_frame2 (st : State) : PairlisControlFrame st (cdrBranch2 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame1 st) (observed_cdr_branch_site_frame .printBranch (cdrBranch1 st))

private theorem observed_cdr_branch_frame3 (st : State) : PairlisControlFrame st (cdrBranch3 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame2 st) (observed_cdr_branch_site_frame .readCompare (cdrBranch2 st))

private theorem observed_cdr_branch_frame4 (st : State) : PairlisControlFrame st (cdrBranch4 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame3 st) (observed_cdr_branch_site_frame .readBranch (cdrBranch3 st))

private theorem observed_cdr_branch_frame5 (st : State) : PairlisControlFrame st (cdrBranch5 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame4 st) (observed_cdr_branch_site_frame .carCompare (cdrBranch4 st))

private theorem observed_cdr_branch_frame6 (st : State) : PairlisControlFrame st (cdrBranch6 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame5 st) (observed_cdr_branch_site_frame .carBranch (cdrBranch5 st))

private theorem observed_cdr_branch_frame7 (st : State) : PairlisControlFrame st (cdrBranch7 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame6 st) (observed_cdr_branch_site_frame .consCompare (cdrBranch6 st))

private theorem observed_cdr_branch_frame8 (st : State) : PairlisControlFrame st (cdrBranch8 st) :=
  builtin_control_frame_trans (observed_cdr_branch_frame7 st) (observed_cdr_branch_site_frame .cdrBranch (cdrBranch7 st))


private theorem observed_cdr_code {before out : State} (code : RuntimeCodeLoaded before)
    (frame : PairlisControlFrame before out) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [frame.memory,frame.segments] using code index inside

/-- Actual noncanonical CDR interval tags consume three CMP/JE pairs and
CMP AL42/JB, reaching overlapping SCASW384 after eight instructions. All
intermediate SP/code bounds follow from their complete readonly frames.
The same original actual first-stop tail/world/events are retained. -/
theorem cdr_branch_bounded_until {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=8+remaining ∧
      BiosExecutionUntil halt remaining (cdrBranch8 before) actual world after events ∧
      RuntimeCodeLoaded (cdrBranch8 before) ∧ PairlisControlFrame before (cdrBranch8 before) ∧
      (cdrBranch8 before).ip=384 := by
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have ips := cdr_branch_ips word low notPrint notRead notCar entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .printCompare entry
    (excluded _ bounded) (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (cdrBranch1 before) actual world after events at tail1
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame1 before)) .printBranch ips.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame1 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt count2 (cdrBranch2 before) actual world after events at tail2
  obtain ⟨count3,cost3,tail3⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame2 before)) .readCompare ips.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame2 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail2
  change BiosExecutionUntil halt count3 (cdrBranch3 before) actual world after events at tail3
  obtain ⟨count4,cost4,tail4⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame3 before)) .readBranch ips.2.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame3 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail3
  change BiosExecutionUntil halt count4 (cdrBranch4 before) actual world after events at tail4
  obtain ⟨count5,cost5,tail5⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame4 before)) .carCompare ips.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame4 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail4
  change BiosExecutionUntil halt count5 (cdrBranch5 before) actual world after events at tail5
  obtain ⟨count6,cost6,tail6⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame5 before)) .carBranch ips.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame5 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail5
  change BiosExecutionUntil halt count6 (cdrBranch6 before) actual world after events at tail6
  obtain ⟨count7,cost7,tail7⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame6 before)) .consCompare ips.2.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame6 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail6
  change BiosExecutionUntil halt count7 (cdrBranch7 before) actual world after events at tail7
  obtain ⟨count8,cost8,tail8⟩ := builtin_fixed_until_cpu_head (observed_cdr_code code (observed_cdr_branch_frame7 before)) .cdrBranch ips.2.2.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_cdr_branch_frame7 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail7
  change BiosExecutionUntil halt count8 (cdrBranch8 before) actual world after events at tail8
  have frame := cdr_branch_frame before
  exact ⟨count8,by omega,tail8,observed_cdr_code code frame,frame,ips.2.2.2.2.2.2.2⟩

/-- Actual CDR suffix is SCASW384/MOV385/RET387. SCASW reads arbitrary ES
comparison bytes and advances DI, but preserves SP. First-return count3 and
silent world/exact endpoint follow without matching observed count or ES=DS. -/
theorem cdr_suffix_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=384)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=3 ∧ actual=cdrRun before ∧ after=world ∧ events=[] := by
  obtain ⟨carCount,cost,tail⟩ := builtin_fixed_until_cpu_head code .cdrAdvance entry (by simp)
    (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil _ carCount (cdr1 before) actual world after events at tail
  have carCode : RuntimeCodeLoaded (cdr1 before) := code
  have carSp : (cdr1 before).regs .sp=before.regs .sp := rfl
  have carIp : (cdr1 before).ip=385 := by
    change before.ip+1=385
    rw [entry]
    rfl
  have firstCar : BiosExecutionUntil
      (fun current => ((cdr1 before).regs .sp).toNat<(current.regs .sp).toNat)
      carCount (cdr1 before) actual world after events := by
    simpa only [carSp] using tail
  have result := quote_car_observed_first_return carCode carIp (by simpa only [carSp] using upper) firstCar
  have same : actual=cdrRun before := result.2.1
  exact ⟨by have carCountSame := result.1; omega,same,result.2.2.1,result.2.2.2⟩

/-- Any actual CDR builtin tail first return has eleven instructions, including
all noncanonical tags. Actual flags and the same tail determine its count,
endpoint, world and events; the original execution models are retained. -/
theorem cdr_builtin_observed_first_return {count symbol : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=11 ∧ actual=cdrBuiltinTailRun before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨suffixCount,cost,tail,suffixCode,frame,suffixIp⟩ :=
    cdr_branch_bounded_until word kind code entry (Nat.le_refl _) excluded observed
  have sp := congrFun frame.registers .sp
  have firstSuffix : BiosExecutionUntil
      (fun current => ((cdrBranch8 before).regs .sp).toNat<(current.regs .sp).toNat)
      suffixCount (cdrBranch8 before) actual world after events := by
    simpa only [sp] using tail
  have result := cdr_suffix_observed_first_return suffixCode suffixIp (by simpa only [sp] using upper) firstSuffix
  have same : actual=cdrBuiltinTailRun before := result.2.1
  exact ⟨by have suffixCost := result.1; omega,same,result.2.2.1,result.2.2.2,
    bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.cdr_branch_bounded_until
#print axioms SectorLisp.X86.cdr_suffix_observed_first_return
#print axioms SectorLisp.X86.cdr_builtin_observed_first_return
