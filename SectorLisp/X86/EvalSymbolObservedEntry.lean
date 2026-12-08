import SectorLisp.X86.EvalNilObservedFirstReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem symbol_observed_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

/-- An actual nonzero symbol dispatch consumes TEST/JZ/JNS and retains observed AF.
Defined ZF/SF and the low nonzero encoded word derive the actual374 target. All
three inputs preserve SP below the original outer ceiling; same tail kept. -/
theorem eval_symbol_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (nonzero : before.regs .ax≠0) (atom : (before.regs .ax).toNat<32768) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalAtomSymbol auxiliary before) out world after events ∧
      RuntimeCodeLoaded (evalAtomSymbol auxiliary before) ∧
      EvalReadOnly before (evalAtomSymbol auxiliary before) ∧ (evalAtomSymbol auxiliary before).ip=374 := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    eval_atom_until_cpu_head code .test entry (excluded _ bounded) observed
  change BiosExecutionUntil halt testCount (evalAtomTest auxiliary before) out world after events at testTail
  have testFrame := eval_atom_test_frame auxiliary before
  have testCode := symbol_observed_code code testFrame.memory testFrame.segments
  obtain ⟨branchAuxiliary,branchCount,branchCost,branchTail⟩ :=
    eval_atom_until_cpu_head testCode .nilBranch (eval_atom_test_ip auxiliary entry)
      (excluded _ (by simpa only [congrFun testFrame.registers .sp] using bounded)) testTail
  rw [eval_atom_base_action .nilBranch (by decide) _ branchAuxiliary] at branchTail
  change BiosExecutionUntil halt branchCount (evalAtomZero auxiliary before) out world after events at branchTail
  have zeroFrame := eval_atom_zero_frame auxiliary before
  have zeroCode := symbol_observed_code code zeroFrame.memory zeroFrame.segments
  have zero : (evalAtomTest auxiliary before).flags.zero=false := by
    cases flag : (evalAtomTest auxiliary before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((eval_atom_test_flags auxiliary before).1.mp flag))
  have sign := (eval_atom_test_flags auxiliary before).2.mpr atom
  have zeroIp : (evalAtomZero auxiliary before).ip=413 := by
    rw [eval_atom_zero_ip auxiliary entry,zero]
    rfl
  obtain ⟨symbolAuxiliary,remaining,symbolCost,tail⟩ :=
    eval_atom_until_cpu_head zeroCode .symbolBranch zeroIp
      (excluded _ (by simpa only [congrFun zeroFrame.registers .sp] using bounded)) branchTail
  rw [eval_atom_base_action .symbolBranch (by decide) _ symbolAuxiliary] at tail
  change BiosExecutionUntil halt remaining (evalAtomSymbol auxiliary before) out world after events at tail
  have frame := eval_atom_symbol_frame auxiliary before
  exact ⟨auxiliary,remaining,by omega,tail,symbol_observed_code code frame.memory frame.segments,frame,
    eval_atom_symbol_ip auxiliary entry zero sign⟩


/-- The semantic atom bound and encoded input word derive raw nonzero AX and
its low interval. No branch destination or desired lookup result is supplied. -/
theorem eval_symbol_input_word {semantic : AssemblyLisp.EvalState} {before : State} {symbol : Nat}
    (different : symbol≠0) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (word : before.regs .ax=encodePtr (.atom symbol)) :
    before.regs .ax≠0 ∧ (before.regs .ax).toNat<32768 := by
  have symbolBound : symbol<32768 := bound
  have encoded : (encodePtr (.atom symbol)).toNat=symbol := by
    simp only [encodePtr,BitVec.toNat_ofNat]
    omega
  constructor
  · intro zero
    have equality := congrArg BitVec.toNat (word.symm.trans zero)
    rw [encoded,show (0 : Word).toNat=0 from by decide] at equality
    exact different equality
  · rw [word,encoded]
    exact symbolBound

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_symbol_bounded_until_dispatch
#print axioms SectorLisp.X86.eval_symbol_input_word
