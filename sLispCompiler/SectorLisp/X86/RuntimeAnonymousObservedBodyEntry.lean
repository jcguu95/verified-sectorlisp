import SectorLisp.X86.ApplyAnonymousObservedEntry
import SectorLisp.X86.PairlisCountObservedLoop
import SectorLisp.X86.EvCadrObservedBodyEntry
import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.X86.ApplyBodyEntry

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem anonymous_observed_cancel_two (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The actual first-stop observation derives the complete anonymous body
entry: real six-instruction setup, original finite Pairlis counted induction,
and actual POP/CDR/CAR. The saved tail comes from PUSH and surviving caller
words; body reads use the current post-Pairlis heap. The original caller room
supplies the full body reserve after POP restores SP. Names, spare RAM and the
recursive invariant are derived, with no child execution, count or post oracle. -/
theorem runtime_apply_anonymous_observed_body_entry {input : RuntimeEvalState}
    {before actual : State} {limit bodyReserve count address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (observed : BiosExecutionUntil
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual input.eval.world after events) :
    ∃ (rounds remaining : Nat) (child : State),
      AssemblyLisp.PairlisCount input.eval.data parameters arguments environment data extended rounds ∧
      count=25*rounds+11+remaining ∧
      BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining child actual input.eval.world after events ∧
      ApplyBodyEntryPost input.eval before child data functionTail parameters extended bodyTail body
        (runtimeNames input) input.finish ∧
      RuntimeEvalEntry (runtimePairlis input data) child limit bodyReserve body extended ∧
      RuntimeRecursiveInvariant (runtimePairlis input data) := by
  let halt : State → Prop := fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat
  have excluded : ∀ machine : State, (machine.regs .sp).toNat≤(before.regs .sp).toNat → ¬halt machine := by
    intro machine bounded stopped
    dsimp [halt] at stopped
    omega
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have covered : 6≤max 16 bodyReserve := by omega
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have parametersBound := (assembly_fetch_words parent.representation.runtime.evaluation tailCell).1.1
  have currentInvariant := (runtime_pairlis_recursive_invariant parent invariant parametersBound bindings).1
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : input.eval.data.next+2*rounds<8192 := by
    rw [←AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  obtain ⟨auxiliary,pairlisCount,prefixCost,prefixUntil,observedPrefix,prefixSpare,pairlisParent,
      pairlisIp,parameterWord,argumentWord,savedTail,prefixStack,prefixSteps⟩ :=
    runtime_apply_anonymous_observed_entry (halt := halt) parent functionCell tailCell covered
      (Nat.le_refl _) excluded observed
  have startNat : ((applyAnonymousPrefix auxiliary before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [prefixStack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have startBounded : ((applyAnonymousPrefix auxiliary before).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [startNat]
    omega
  obtain ⟨middle,evcadrCount,pairlisCost,pairlisUntil,bindingPost,currentSpare,currentParent⟩ :=
    runtime_pairlis_count_bounded_until counted input rfl pairlisParent pairlisIp (by decide)
      parameterWord argumentWord space startBounded excluded prefixUntil
  have middleNat : (middle.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [bindingPost.stack,startNat]
  have savedWord : loadWord middle .ss (middle.regs .sp)=encodePtr functionTail := by
    rw [bindingPost.stack]
    exact (bindingPost.callerWords ((applyAnonymousPrefix auxiliary before).regs .sp)
      (Nat.le_refl _) (by rw [startNat]; have upper := parent.room.upper; omega)).trans savedTail
  have restoredStack : middle.regs .sp+2=before.regs .sp := by
    rw [bindingPost.stack,prefixStack]
    exact anonymous_observed_cancel_two _
  have originalRoom : RuntimeStackRoom input before limit bodyReserve :=
    runtime_stack_room_weaken parent.room (Nat.le_max_right 16 bodyReserve)
  obtain ⟨remaining,bodyCost,bodyUntil,bodyPost,bodyEntry⟩ :=
    runtime_evcadr_original_room_bounded_until currentParent bindingPost.continuation originalRoom rfl
      restoredStack savedWord currentTail currentBody (by rw [middleNat]; omega)
      (Nat.le_refl _) excluded pairlisUntil
  have currentTable : SymbolTableRep (evCadr3 middle) (runtimeNames input) input.finish :=
    symbol_scan_to_table bodyEntry.representation.runtime.symbols
  have setup : ApplyBodyEntryPost input.eval before (evCadr3 middle) data functionTail parameters
      extended bodyTail body (runtimeNames input) input.finish :=
    ⟨applyAnonymousPrefix auxiliary before,observedPrefix,middle,bindingPost,bodyPost,currentTable⟩
  refine ⟨rounds,remaining,evCadr3 middle,counted,?_,bodyUntil,setup,bodyEntry,currentInvariant⟩
  unfold AssemblyLisp.pairlisInstructionCount at pairlisCost
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_anonymous_observed_body_entry
