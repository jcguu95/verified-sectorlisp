import SectorLisp.X86.EvalNilObservedFirstReturn
import SectorLisp.X86.EvalCellRuntime

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem cell_observed_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

/-- An actual cell dispatch consumes TEST/JZ/JNS and retains observed AF.
Defined ZF/SF and the high encoded word derive the actual415 target. All
three inputs preserve SP below the original outer ceiling; same tail kept. -/
theorem eval_cell_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (high : 32768≤(before.regs .ax).toNat) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalCellDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (evalCellDispatch auxiliary before) ∧
      EvalReadOnly before (evalCellDispatch auxiliary before) ∧ (evalCellDispatch auxiliary before).ip=415 := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    eval_atom_until_cpu_head code .test entry (excluded _ bounded) observed
  change BiosExecutionUntil halt testCount (evalAtomTest auxiliary before) out world after events at testTail
  have testFrame := eval_atom_test_frame auxiliary before
  have testCode := cell_observed_code code testFrame.memory testFrame.segments
  obtain ⟨branchAuxiliary,branchCount,branchCost,branchTail⟩ :=
    eval_atom_until_cpu_head testCode .nilBranch (eval_atom_test_ip auxiliary entry)
      (excluded _ (by simpa only [congrFun testFrame.registers .sp] using bounded)) testTail
  rw [eval_atom_base_action .nilBranch (by decide) _ branchAuxiliary] at branchTail
  change BiosExecutionUntil halt branchCount (evalAtomZero auxiliary before) out world after events at branchTail
  have zeroFrame := eval_atom_zero_frame auxiliary before
  have zeroCode := cell_observed_code code zeroFrame.memory zeroFrame.segments
  have flags := eval_cell_test_flags auxiliary high
  have zeroIp : (evalAtomZero auxiliary before).ip=413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  obtain ⟨symbolAuxiliary,remaining,symbolCost,tail⟩ :=
    eval_atom_until_cpu_head zeroCode .symbolBranch zeroIp
      (excluded _ (by simpa only [congrFun zeroFrame.registers .sp] using bounded)) branchTail
  rw [eval_atom_base_action .symbolBranch (by decide) _ symbolAuxiliary] at tail
  change BiosExecutionUntil halt remaining (evalCellDispatch auxiliary before) out world after events at tail
  have frame := eval_atom_symbol_frame auxiliary before
  exact ⟨auxiliary,remaining,by omega,tail,cell_observed_code code frame.memory frame.segments,frame,
    eval_cell_dispatch_ip auxiliary entry high⟩

/-- Every fixed cell header head is recovered from the consumed binary
window. CPU-only inversion keeps the original events/world and first-stop
remainder; its fixed action is justified by the actual instruction. -/
theorem eval_cell_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvalCellSite)
    (entry : before.ip=BitVec.ofNat 16 (evalCellSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (evalCellSiteOffset site) (evalCellSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := eval_cell_site_certificate site ((fetch before).drop (evalCellSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  have same := eval_cell_site_exact code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨remaining,cost,tail⟩

/-- Actual XCHG415/LODSW416/CMP417/MOV420 header consumes four steps.
All input SP bounds are derived from these read-only register actions; the
same actual tail and complete header frame/code are retained at422. -/
theorem eval_cell_bounded_until_header {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=415)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (evalCell4 before) out world after events ∧
      RuntimeCodeLoaded (evalCell4 before) ∧ EvalCellFrame before (evalCell4 before) ∧ (evalCell4 before).ip=422 := by
  have firstCode : RuntimeCodeLoaded (evalCell1 before) := code
  have secondCode : RuntimeCodeLoaded (evalCell2 before) := firstCode
  have thirdCode : RuntimeCodeLoaded (evalCell3 before) := secondCode
  have firstSp : (evalCell1 before).regs .sp=before.regs .sp := rfl
  have secondSp : (evalCell2 before).regs .sp=before.regs .sp := rfl
  have thirdSp : (evalCell3 before).regs .sp=before.regs .sp := rfl
  have firstIp : (evalCell1 before).ip=416 := by
    change before.ip+1=416
    rw [entry]
    rfl
  have secondIp : (evalCell2 before).ip=417 := by
    change (evalCell1 before).ip+1=417
    rw [firstIp]
    rfl
  have thirdIp : (evalCell3 before).ip=420 := by
    change (evalCell2 before).ip+3=420
    rw [secondIp]
    rfl
  obtain ⟨firstCount,firstCost,firstTail⟩ := eval_cell_until_cpu_head code .expression entry (excluded _ bounded) observed
  change BiosExecutionUntil halt firstCount (evalCell1 before) out world after events at firstTail
  obtain ⟨secondCount,secondCost,secondTail⟩ := eval_cell_until_cpu_head firstCode .operator firstIp
    (excluded _ (by simpa only [firstSp] using bounded)) firstTail
  change BiosExecutionUntil halt secondCount (evalCell2 before) out world after events at secondTail
  obtain ⟨thirdCount,thirdCost,thirdTail⟩ := eval_cell_until_cpu_head secondCode .quoteCompare secondIp
    (excluded _ (by simpa only [secondSp] using bounded)) secondTail
  change BiosExecutionUntil halt thirdCount (evalCell3 before) out world after events at thirdTail
  obtain ⟨remaining,lastCost,tail⟩ := eval_cell_until_cpu_head thirdCode .arguments thirdIp
    (excluded _ (by simpa only [thirdSp] using bounded)) thirdTail
  change BiosExecutionUntil halt remaining (evalCell4 before) out world after events at tail
  have frame := eval_cell_header_frame before
  have finalIp : (evalCell4 before).ip=422 := by
    change (evalCell3 before).ip+2=422
    rw [thirdIp]
    rfl
  exact ⟨remaining,by omega,tail,cell_observed_code code frame.memory frame.segments,frame,finalIp⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cell_bounded_until_dispatch
#print axioms SectorLisp.X86.eval_cell_until_cpu_head
#print axioms SectorLisp.X86.eval_cell_bounded_until_header
