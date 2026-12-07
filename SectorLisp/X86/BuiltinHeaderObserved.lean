import SectorLisp.X86.BuiltinApplyFrame
import SectorLisp.X86.ApplyBuiltinUntilEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_header_branch_stack (before : State) (condition : Condition) (offset : Word) (length : Nat) :
    (execute (.branch condition offset) length before).regs .sp=before.regs .sp := by
  simp only [execute]
  split <;> rfl

private theorem observed_header_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

/-- Every represented low symbol forces the actual low-builtin CMP/JA/MOV/JE header path.
Each of the four real CPU inputs remains below the outer stack ceiling.
The original full header frame/code and the same remaining trace are kept. -/
theorem builtin_header_bounded_until_low {halt : State → Prop} {ceiling count symbol : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (low : symbol≤50) (code : RuntimeCodeLoaded before) (entry : before.ip=251)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (builtinHeader4 before) out world after events ∧
      RuntimeCodeLoaded (builtinHeader4 before) ∧ BuiltinHeaderFrame before (builtinHeader4 before) ∧
      (builtinHeader4 before).ip=(if symbol=50 then BitVec.ofNat 16 367 else BitVec.ofNat 16 260) := by
  have ips := builtin_header_ips (symbol := symbol) word low entry
  obtain ⟨firstCount,firstCost,firstTail⟩ :=
    builtin_fixed_until_cpu_head code .limit entry (excluded _ bounded)
      (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt firstCount (builtinHeader1 before) out world after events at firstTail
  have firstFrame := builtin_site_memory_frame .limit false before
  have firstCode : RuntimeCodeLoaded (builtinHeader1 before) := observed_header_code code firstFrame.1 firstFrame.2
  have firstSp : (builtinHeader1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨secondCount,secondCost,secondTail⟩ :=
    builtin_fixed_until_cpu_head firstCode .resolve ips.1
      (excluded _ (by simpa only [firstSp] using bounded)) (by decide) (by decide) (by decide) firstTail
  change BiosExecutionUntil halt secondCount (builtinHeader2 before) out world after events at secondTail
  have secondFrame := builtin_site_memory_frame .resolve false (builtinHeader1 before)
  have secondCode : RuntimeCodeLoaded (builtinHeader2 before) := observed_header_code firstCode secondFrame.1 secondFrame.2
  have secondSp : (builtinHeader2 before).regs .sp=(builtinHeader1 before).regs .sp :=
    observed_header_branch_stack (builtinHeader1 before) .above (signedByte 73) 2
  obtain ⟨thirdCount,thirdCost,thirdTail⟩ :=
    builtin_fixed_until_cpu_head secondCode .first ips.2.1
      (excluded _ (by simpa only [secondSp,firstSp] using bounded)) (by decide) (by decide) (by decide) secondTail
  change BiosExecutionUntil halt thirdCount (builtinHeader3 before) out world after events at thirdTail
  have thirdFrame := builtin_site_memory_frame .first false (builtinHeader2 before)
  have thirdCode : RuntimeCodeLoaded (builtinHeader3 before) := observed_header_code secondCode thirdFrame.1 thirdFrame.2
  have thirdSp : (builtinHeader3 before).regs .sp=(builtinHeader2 before).regs .sp := rfl
  obtain ⟨remaining,lastCost,tail⟩ :=
    builtin_fixed_until_cpu_head thirdCode .atomBranch ips.2.2.1
      (excluded _ (by simpa only [thirdSp,secondSp,firstSp] using bounded))
      (by decide) (by decide) (by decide) thirdTail
  change BiosExecutionUntil halt remaining (builtinHeader4 before) out world after events at tail
  have frame := builtin_header_frame before
  exact ⟨remaining,by omega,tail,observed_header_code code frame.memory frame.segments,frame,
    ips.2.2.2⟩


/-- Actual Apply334/336 and the low builtin header consume six CPU steps.
The original TEST AF is retained; low symbol bounds derive251 and the later
367/260 target. Both complete frames and the same first-stop tail survive. -/
theorem apply_builtin_bounded_until_header {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (low : symbol≤50)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=6+remaining ∧
      BiosExecutionUntil halt remaining (builtinHeader4 (applyDispatch auxiliary before)) actual world after events ∧
      RuntimeCodeLoaded (builtinHeader4 (applyDispatch auxiliary before)) ∧
      PairlisControlFrame before (applyDispatch auxiliary before) ∧
      BuiltinHeaderFrame (applyDispatch auxiliary before) (builtinHeader4 (applyDispatch auxiliary before)) ∧
      (builtinHeader4 (applyDispatch auxiliary before)).ip=
        (if symbol=50 then BitVec.ofNat 16 367 else BitVec.ofNat 16 260) := by
  obtain ⟨auxiliary,headerCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,target,dispatchTrace⟩ :=
    apply_bounded_until_dispatch code entry bounded excluded observed
  have atomBound : symbol<32768 := by omega
  have dispatchIp := apply_atom_dispatch_ip word atomBound entry auxiliary
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨remaining,headerCost,tail,headerCode,headerFrame,headerIp⟩ :=
    builtin_header_bounded_until_low dispatchWord low dispatchCode dispatchIp
      (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  exact ⟨auxiliary,remaining,by omega,tail,headerCode,dispatchFrame,headerFrame,headerIp⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_header_bounded_until_low
#print axioms SectorLisp.X86.apply_builtin_bounded_until_header
