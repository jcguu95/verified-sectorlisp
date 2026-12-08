import SectorLisp.X86.BiosFullFirstStopExact
import SectorLisp.X86.EvalQuoteObservedFirstReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_assoc_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

private theorem observed_assoc_enter_frame (before : State) : AssocLoopFrame before (assocEnter before) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apartDi apartSi
  cases reg <;> simp_all [assocEnter,assocSiteInstruction,FullCore.execute,
    SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp]

/-- Actual Assoc entry MOV374 transfers the original DX environment to SI.
SP and the complete entry frame/code remain below the caller ceiling. The
same observed first-stop remainder continues at376; no lookup result assumed. -/
theorem assoc_bounded_until_enter {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=374)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world next events) :
    ∃ remaining, count=1+remaining ∧
      BiosExecutionUntil halt remaining (assocEnter before) actual world next events ∧
      RuntimeCodeLoaded (assocEnter before) ∧ AssocLoopFrame before (assocEnter before) ∧
      (assocEnter before).ip=376 ∧ (assocEnter before).regs .si=before.regs .dx := by
  obtain ⟨remaining,cost,tail⟩ := bios_full_until_cpu_head (assoc_site_step code .enter entry)
    (excluded _ bounded) observed
  change BiosExecutionUntil halt remaining (assocEnter before) actual world next events at tail
  have frame := observed_assoc_enter_frame before
  have target : (assocEnter before).ip=376 := by
    change before.ip+2=376
    rw [entry]
    rfl
  exact ⟨remaining,by omega,tail,observed_assoc_code code frame.memory frame.segments,frame,target,rfl⟩

/-- Every actual Assoc iteration consumes MOV376/MOV378/SCASW380/JNE381.
SP stays below the original ceiling at all four inputs, and the original
loop frame, code, actual SCASW ZF and same first-stop remainder are retained.
The resulting383/376 branch is derived from the actual flag. -/
theorem assoc_bounded_until_iteration {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=376)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world next events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (assoc4 before) actual world next events ∧
      RuntimeCodeLoaded (assoc4 before) ∧ AssocLoopFrame before (assoc4 before) ∧
      (assoc4 before).ip=(if (assoc3 before).flags.zero then BitVec.ofNat 16 383 else BitVec.ofNat 16 376) := by
  have firstCode : RuntimeCodeLoaded (assoc1 before) := code
  have secondCode : RuntimeCodeLoaded (assoc2 before) := firstCode
  have thirdCode : RuntimeCodeLoaded (assoc3 before) := secondCode
  have firstSp : (assoc1 before).regs .sp=before.regs .sp := rfl
  have secondSp : (assoc2 before).regs .sp=before.regs .sp := rfl
  have thirdSp : (assoc3 before).regs .sp=before.regs .sp := rfl
  have firstIp : (assoc1 before).ip=378 := by
    change before.ip+2=378
    rw [entry]
    rfl
  have secondIp : (assoc2 before).ip=380 := by
    change (assoc1 before).ip+2=380
    rw [firstIp]
    rfl
  have thirdIp : (assoc3 before).ip=381 := by
    change (assoc2 before).ip+1=381
    rw [secondIp]
    rfl
  obtain ⟨firstCount,firstCost,firstTail⟩ := bios_full_until_cpu_head (assoc_site_step code .head entry)
    (excluded _ bounded) observed
  change BiosExecutionUntil halt firstCount (assoc1 before) actual world next events at firstTail
  obtain ⟨secondCount,secondCost,secondTail⟩ := bios_full_until_cpu_head (assoc_site_step firstCode .tail firstIp)
    (excluded _ (by simpa only [firstSp] using bounded)) firstTail
  change BiosExecutionUntil halt secondCount (assoc2 before) actual world next events at secondTail
  obtain ⟨thirdCount,thirdCost,thirdTail⟩ := bios_full_until_cpu_head (assoc_site_step secondCode .compare secondIp)
    (excluded _ (by simpa only [secondSp] using bounded)) secondTail
  change BiosExecutionUntil halt thirdCount (assoc3 before) actual world next events at thirdTail
  obtain ⟨remaining,lastCost,tail⟩ := bios_full_until_cpu_head (assoc_site_step thirdCode .branch thirdIp)
    (excluded _ (by simpa only [thirdSp] using bounded)) thirdTail
  change BiosExecutionUntil halt remaining (assoc4 before) actual world next events at tail
  have frame := assoc_loop_frame before
  exact ⟨remaining,by omega,tail,observed_assoc_code code frame.memory frame.segments,frame,assoc_loop_ip entry⟩

/-- Every arbitrary actual Assoc hit-suffix first return is CMP383/CAR385/
RET387. CMP preserves SP before the shared CAR first-return theorem applies.
Three steps, the actual saved-word return and silent world are conclusions. -/
theorem assoc_finish_observed_first_return {count : Nat} {before actual : State}
    {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=383)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next events) :
    count=3 ∧ actual=assocFinish3 before ∧ next=world ∧ events=[] := by
  obtain ⟨carCount,cost,tail⟩ := bios_full_until_cpu_head (assoc_site_step code .skip entry) (by simp) observed
  change BiosExecutionUntil _ carCount (assocFinish1 before) actual world next events at tail
  have carCode : RuntimeCodeLoaded (assocFinish1 before) := code
  have carSp : (assocFinish1 before).regs .sp=before.regs .sp := rfl
  have carIp : (assocFinish1 before).ip=385 := by
    change before.ip+2=385
    rw [entry]
    rfl
  have firstCar : BiosExecutionUntil
      (fun current => ((assocFinish1 before).regs .sp).toNat<(current.regs .sp).toNat)
      carCount (assocFinish1 before) actual world next events := by
    simpa only [carSp] using tail
  have result := quote_car_observed_first_return carCode carIp (by simpa only [carSp] using upper) firstCar
  have same : actual=assocFinish3 before := result.2.1
  exact ⟨by have carCountSame := result.1; omega,same,result.2.2.1,result.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assoc_bounded_until_enter
#print axioms SectorLisp.X86.assoc_bounded_until_iteration
#print axioms SectorLisp.X86.assoc_finish_observed_first_return
