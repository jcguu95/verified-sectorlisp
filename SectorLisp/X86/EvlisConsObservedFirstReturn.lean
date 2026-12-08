import SectorLisp.X86.ConsObservedFirstReturn
import SectorLisp.X86.EvlisRuntimeSpareBios

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Any actual POP239/Cons first return consumes exactly seven instructions.
POP restores the original caller ceiling; the existing ConsSpace proof then
protects code/caller bytes through both actual heap stores and RET. The new
cell, old heap and complete allocation post follow from the actual stores. -/
theorem evlis_cons_observed_first_return {semantic : AssemblyLisp.EvalState}
    {before actual : State} {count : Nat} {headValue tailValues : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (savedHead : loadWord before .ss (before.regs .sp)=encodePtr headValue)
    (tailWord : before.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue) (tailBound : PtrInHeap semantic.data.next tailValues)
    (code : RuntimeCodeLoaded before) (entry : before.ip=239) (room : semantic.data.next+1<8192)
    (bx : before.regs .bx=2) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      count before actual world after events) :
    count=7 ∧ actual=evlisCons before ∧ after=world ∧ events=[] ∧
      EvlisConsPost semantic before actual headValue tailValues ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have popStep : FullCore.step before=some (evlisConsPop before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di))
      (length := 1) code 239 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨remaining,popCost,popTail⟩ := bios_until_full_cpu_head popStep (by omega) observed
  have popRep := evlis_cons_pop_rep rep
  have popCode : RuntimeCodeLoaded (evlisConsPop before) := code
  have popEntry : (evlisConsPop before).ip=240 := by
    change before.ip+1=240
    rw [entry]
    rfl
  have popStack : (evlisConsPop before).regs .sp=before.regs .sp+2 := rfl
  have popNat : ((evlisConsPop before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [popStack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  have popLower : 512≤((evlisConsPop before).regs .sp).toNat := by rw [popNat]; omega
  have popUpper : ((evlisConsPop before).regs .sp).toNat+1<32768 := by rw [popNat]; exact upper
  have layout := machineHeap_cons_layout popRep.heap room cs ss bx popLower popUpper
  have consTrace : BiosExecutionUntil
      (fun current => ((evlisConsPop before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evlisConsPop before) actual world after events := by
    simpa only [popNat] using popTail
  obtain ⟨consCost,same,worldSound,eventSound,consCpu,consBios⟩ :=
    cons_observed_first_return popCode popEntry (cons_space_of_layout layout) popUpper consTrace
  have expected : actual=evlisCons before := same
  have post := (evlis_cons_execution rep savedHead tailWord headBound tailBound code entry room bx cs ss lower upper).2.2.1
  exact ⟨by omega,expected,worldSound,eventSound,by simpa only [expected] using post,
    bios_until_steps observed,bios_until_raw observed⟩

/-- The actual seven-step first return also supplies full runtime names,
cache and spare RAM for the allocated semantic state. Capacity is explicit;
no allocated output, desired count or endpoint is supplied as a premise. -/
theorem evlis_cons_runtime_observed_first_return {semantic : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit count : Nat} {headValue tailValues : Ptr}
    {after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit)
    (savedHead : loadWord before .ss (before.regs .sp)=encodePtr headValue)
    (tailWord : before.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.eval.data.next headValue) (tailBound : PtrInHeap semantic.eval.data.next tailValues)
    (code : RuntimeCodeLoaded before) (entry : before.ip=239) (room : semantic.eval.data.next+1<8192)
    (bx : before.regs .bx=2) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      count before actual semantic.eval.world after events) :
    count=7 ∧ actual=evlisCons before ∧ after=semantic.eval.world ∧ events=[] ∧
      EvlisConsPost semantic.eval before actual headValue tailValues ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeAlloc semantic headValue tailValues) actual limit ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual semantic.eval.world after events := by
  obtain ⟨cost,same,worldSound,eventSound,post,cpu,bios⟩ := evlis_cons_observed_first_return
    rep.runtime.evaluation savedHead tailWord headBound tailBound code entry room bx cs ss lower upper observed
  have setup := evlis_cons_runtime_spare_bios rep savedHead tailWord headBound tailBound code entry room bx cs ss lower upper
  have represented : RuntimeSpareRep (AssemblyConcrete.runtimeAlloc semantic headValue tailValues) actual limit := by
    simpa only [same] using setup.2.2
  exact ⟨cost,same,worldSound,eventSound,post,represented,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_cons_observed_first_return
#print axioms SectorLisp.X86.evlis_cons_runtime_observed_first_return
