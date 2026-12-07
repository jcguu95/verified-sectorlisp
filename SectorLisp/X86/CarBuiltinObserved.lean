import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.CarBuiltinTail
import SectorLisp.X86.EvalQuoteObservedFirstReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_car_ip_frame (st : State) (target : Word) : PairlisControlFrame st (setIp st target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_car_compare_frame (st : State) (value : Byte) (target : Word) :
    PairlisControlFrame st (byteAluData (setIp st target) .cmp .al value) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem observed_car_branch_data_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact observed_car_ip_frame st _

private theorem observed_car_branch_site_frame (site : CarBranchSite) (st : State) :
    PairlisControlFrame st (RuntimeCore.execute false (builtinSiteInstruction (carBranchSite site)) 2 st) := by
  cases site <;> first | exact observed_car_compare_frame st _ _ | exact observed_car_branch_data_frame st _ _ _













private theorem observed_car_branch_frame1 (st : State) : PairlisControlFrame st (carBranch1 st) :=
  observed_car_branch_site_frame .printCompare st

private theorem observed_car_branch_frame2 (st : State) : PairlisControlFrame st (carBranch2 st) :=
  builtin_control_frame_trans (observed_car_branch_frame1 st) (observed_car_branch_site_frame .printBranch (carBranch1 st))

private theorem observed_car_branch_frame3 (st : State) : PairlisControlFrame st (carBranch3 st) :=
  builtin_control_frame_trans (observed_car_branch_frame2 st) (observed_car_branch_site_frame .readCompare (carBranch2 st))

private theorem observed_car_branch_frame4 (st : State) : PairlisControlFrame st (carBranch4 st) :=
  builtin_control_frame_trans (observed_car_branch_frame3 st) (observed_car_branch_site_frame .readBranch (carBranch3 st))

private theorem observed_car_branch_frame5 (st : State) : PairlisControlFrame st (carBranch5 st) :=
  builtin_control_frame_trans (observed_car_branch_frame4 st) (observed_car_branch_site_frame .carCompare (carBranch4 st))

private theorem observed_car_branch_frame6 (st : State) : PairlisControlFrame st (carBranch6 st) :=
  builtin_control_frame_trans (observed_car_branch_frame5 st) (observed_car_branch_site_frame .carBranch (carBranch5 st))


private theorem observed_car_code {before out : State} (code : RuntimeCodeLoaded before)
    (frame : PairlisControlFrame before out) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [frame.memory,frame.segments] using code index inside

/-- Actual CMP/JE pairs at260/262,264/266,268/270 consume six instructions
before CAR385. Every input SP bound follows from its complete control frame.
All actual first-stop count/world/events and the same tail are retained. -/
theorem car_branch_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=34) (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=6+remaining ∧
      BiosExecutionUntil halt remaining (carBranch6 before) actual world after events ∧
      RuntimeCodeLoaded (carBranch6 before) ∧ PairlisControlFrame before (carBranch6 before) ∧
      (carBranch6 before).ip=385 := by
  have ips := car_branch_ips word entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .printCompare entry
    (excluded _ bounded) (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (carBranch1 before) actual world after events at tail1
  obtain ⟨count2,cost2,tail2⟩ := builtin_fixed_until_cpu_head (observed_car_code code (observed_car_branch_frame1 before)) .printBranch ips.1
    (excluded _ (by simpa only [congrFun (observed_car_branch_frame1 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt count2 (carBranch2 before) actual world after events at tail2
  obtain ⟨count3,cost3,tail3⟩ := builtin_fixed_until_cpu_head (observed_car_code code (observed_car_branch_frame2 before)) .readCompare ips.2.1
    (excluded _ (by simpa only [congrFun (observed_car_branch_frame2 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail2
  change BiosExecutionUntil halt count3 (carBranch3 before) actual world after events at tail3
  obtain ⟨count4,cost4,tail4⟩ := builtin_fixed_until_cpu_head (observed_car_code code (observed_car_branch_frame3 before)) .readBranch ips.2.2.1
    (excluded _ (by simpa only [congrFun (observed_car_branch_frame3 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail3
  change BiosExecutionUntil halt count4 (carBranch4 before) actual world after events at tail4
  obtain ⟨count5,cost5,tail5⟩ := builtin_fixed_until_cpu_head (observed_car_code code (observed_car_branch_frame4 before)) .carCompare ips.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_car_branch_frame4 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail4
  change BiosExecutionUntil halt count5 (carBranch5 before) actual world after events at tail5
  obtain ⟨count6,cost6,tail6⟩ := builtin_fixed_until_cpu_head (observed_car_code code (observed_car_branch_frame5 before)) .carBranch ips.2.2.2.2.1
    (excluded _ (by simpa only [congrFun (observed_car_branch_frame5 before).registers .sp] using bounded)) (by decide) (by decide) (by decide) tail5
  change BiosExecutionUntil halt count6 (carBranch6 before) actual world after events at tail6
  have frame := car_branch_frame before
  exact ⟨count6,by omega,tail6,observed_car_code code frame,frame,ips.2.2.2.2.2⟩

/-- Arbitrary actual CAR builtin tail first return contains the six fixed
comparisons/branches followed by real MOV/RET. Its eight-step count, endpoint,
world and empty events are conclusions; no matching count is assumed. -/
theorem car_builtin_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=34) (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=8 ∧ actual=carBuiltinTailRun before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨carCount,cost,tail,carCode,frame,carIp⟩ :=
    car_branch_bounded_until word code entry (Nat.le_refl _) excluded observed
  have sp := congrFun frame.registers .sp
  have firstCar : BiosExecutionUntil
      (fun current => ((carBranch6 before).regs .sp).toNat<(current.regs .sp).toNat)
      carCount (carBranch6 before) actual world after events := by
    simpa only [sp] using tail
  have result := quote_car_observed_first_return carCode carIp (by simpa only [sp] using upper) firstCar
  have same : actual=carBuiltinTailRun before := result.2.1
  exact ⟨by have carCountSame := result.1; omega,same,result.2.2.1,result.2.2.2,
    bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.car_branch_bounded_until
#print axioms SectorLisp.X86.car_builtin_observed_first_return
