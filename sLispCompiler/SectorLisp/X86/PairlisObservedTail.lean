import SectorLisp.X86.PairlisObservedSecondReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Real XCHG363/POP364/JMP365 restore the saved parameter word and return
to TEST344. The input of JMP is guarded at the actual restored SP, so the
same outer first-stop remainder is retained across the POP. -/
theorem pairlis_tail_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=363)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (restoredBound : (before.regs .sp+2).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (pairlisTail3 before) actual world after events ∧
      RuntimeCodeLoaded (pairlisTail3 before) ∧ (pairlisTail3 before).ip=344 := by
  have firstCode : RuntimeCodeLoaded (pairlisTail1 before) := code
  have secondCode : RuntimeCodeLoaded (pairlisTail2 before) := firstCode
  have firstIp : (pairlisTail1 before).ip=364 := by pairlis_tail_simp; rw [entry]; rfl
  have secondIp : (pairlisTail2 before).ip=365 := by pairlis_tail_simp; rw [entry]; rfl
  have firstSp : (pairlisTail1 before).regs .sp=before.regs .sp := by pairlis_tail_simp
  have secondSp : (pairlisTail2 before).regs .sp=before.regs .sp+2 := by pairlis_tail_simp
  obtain ⟨firstAuxiliary,count1,cost1,tail1⟩ := pairlis_site_until_cpu_head code .newEnvironment entry
    (excluded _ bounded) observed
  change BiosExecutionUntil halt count1 (pairlisTail1 before) actual world after events at tail1
  obtain ⟨secondAuxiliary,count2,cost2,tail2⟩ := pairlis_site_until_cpu_head firstCode .restoreTail firstIp
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  change BiosExecutionUntil halt count2 (pairlisTail2 before) actual world after events at tail2
  obtain ⟨thirdAuxiliary,remaining,cost3,tail⟩ := pairlis_site_until_cpu_head secondCode .repeat secondIp
    (excluded _ (by simpa only [secondSp] using restoredBound)) tail2
  change BiosExecutionUntil halt remaining (pairlisTail3 before) actual world after events at tail
  have known := pairlis_tail_steps code entry
  exact ⟨remaining,by omega,tail,known.2.2,known.2.1⟩

/-- Current full spare survives the readonly actual tail, and the actual
AX result, stack slot and SI give the next loop DX/DI/SI convention. The
saved-parameter word is read by the real POP, with no replacement operand. -/
theorem runtime_pairlis_tail_bounded_until {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit ceiling count : Nat}
    {environment parameters arguments : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before) (entry : before.ip=363)
    (environmentWord : before.regs .ax=encodePtr environment)
    (savedParameters : loadWord before .ss (before.regs .sp)=encodePtr parameters)
    (argumentsWord : before.regs .si=encodePtr arguments)
    (bounded : (before.regs .sp).toNat≤ceiling) (restoredBound : (before.regs .sp+2).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (pairlisTail3 before) actual world after events ∧
      RuntimeSpareRep semantic (pairlisTail3 before) limit ∧ RuntimeCodeLoaded (pairlisTail3 before) ∧
      (pairlisTail3 before).ip=344 ∧ (pairlisTail3 before).regs .dx=encodePtr environment ∧
      (pairlisTail3 before).regs .di=encodePtr parameters ∧ (pairlisTail3 before).regs .si=encodePtr arguments := by
  obtain ⟨remaining,cost,tail,outCode,ip⟩ := pairlis_tail_bounded_until code entry bounded restoredBound excluded observed
  have frame := pairlis_tail_result before
  have outRep := runtime_spare_readonly_rep rep (pairlis_tail_eval_memory rep.runtime.evaluation)
    frame.2.2.2.2.2.2.2.2.1 frame.2.2.2.2.2.2.2.2.2.1
  have inputs := pairlis_tail_next_inputs environmentWord savedParameters argumentsWord
  exact ⟨remaining,cost,tail,outRep,outCode,ip,inputs.1,inputs.2.1,inputs.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_tail_bounded_until
#print axioms SectorLisp.X86.runtime_pairlis_tail_bounded_until
