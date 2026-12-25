import SectorLisp.X86.BiosCoreFirstStopExact

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Real original-Core instruction trace with a bound on each instruction's
input SP. The endpoint is intentionally unbounded, allowing the final RET
to cross the calling frame. This relation contains no desired Lisp result. -/
inductive CoreStackPrefix (ceiling : Nat) : Nat → State → State → Prop where
  | zero (st : State) : CoreStackPrefix ceiling 0 st st
  | succ {count : Nat} {before middle out : State} :
      (before.regs .sp).toNat≤ceiling → SectorLisp.X86.step before=some middle →
      CoreStackPrefix ceiling count middle out → CoreStackPrefix ceiling (count+1) before out

/-- Erasing just the input stack bounds leaves the exact original CPU steps. -/
theorem CoreStackPrefix.trace {ceiling count : Nat} {before out : State}
    (stackPrefix : CoreStackPrefix ceiling count before out) : SectorLisp.X86.Steps count before out := by
  induction stackPrefix with
  | zero st => exact .zero st
  | succ bounded instruction tail ih => exact .succ instruction ih

/-- Child and sibling bounds can be lifted to a common caller ceiling. -/
theorem CoreStackPrefix.weaken {firstCeiling ceiling count : Nat} {before out : State}
    (stackPrefix : CoreStackPrefix firstCeiling count before out) (covered : firstCeiling≤ceiling) :
    CoreStackPrefix ceiling count before out := by
  induction stackPrefix with
  | zero st => exact .zero st
  | succ bounded instruction tail ih => exact .succ (Nat.le_trans bounded covered) instruction ih

/-- Composition retains bounds at every real instruction input. A returned
child endpoint is checked by the next concrete continuation, not postulated. -/
theorem CoreStackPrefix.append {ceiling firstCount secondCount : Nat} {before middle out : State}
    (first : CoreStackPrefix ceiling firstCount before middle)
    (second : CoreStackPrefix ceiling secondCount middle out) :
    CoreStackPrefix ceiling (firstCount+secondCount) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ bounded instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using CoreStackPrefix.succ bounded instruction (ih second)

/-- Stack bounds imply the chosen operational no-stop guards. Every emitted
CPU edge is lifted from its decoded original instruction; BIOS cannot be
substituted for one of these edges. -/
theorem CoreStackPrefix.biosPrefix {halt : State → Prop} {ceiling count : Nat} {before out : State}
    (stackPrefix : CoreStackPrefix ceiling count before out) (world : BiosWorld)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current) :
    BiosExecutionPrefix halt count before out world world [] := by
  induction stackPrefix with
  | zero st => exact .zero st world
  | @succ count before middle out bounded instruction tail ih =>
    exact .cpu (excluded before bounded) ⟨false,RuntimeCore.core_step_all_choices instruction false⟩ ih

/-- An actual trace whose final RET crosses the stack ceiling proves its
first stopping boundary. Any observed first-stop path has the same count and
machine/world/events, with no matching observed count premise. Routine proofs
must derive this stack prefix and endpoint crossing from their real actions. -/
theorem CoreStackPrefix.firstSpReturn {ceiling count : Nat} {before out : State}
    (stackPrefix : CoreStackPrefix ceiling count before out) (crossed : ceiling<(out.regs .sp).toNat)
    (world : BiosWorld) :
    BiosExecutionUntil (fun current => ceiling<(current.regs .sp).toNat) count before out world world [] ∧
      (∀ observedCount actual after events,
        BiosExecutionUntil (fun current => ceiling<(current.regs .sp).toNat)
          observedCount before actual world after events →
        observedCount=count ∧ actual=out ∧ after=world ∧ events=[]) := by
  have guarded := stackPrefix.biosPrefix (halt := fun current => ceiling<(current.regs .sp).toNat) world
    (by intro current bounded stopped; omega)
  have reference := bios_prefix_stop guarded crossed
  exact ⟨reference,fun observedCount actual after events observed =>
    bios_core_first_stop_exact stackPrefix.trace reference observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.CoreStackPrefix.trace
#print axioms SectorLisp.X86.CoreStackPrefix.weaken
#print axioms SectorLisp.X86.CoreStackPrefix.append
#print axioms SectorLisp.X86.CoreStackPrefix.biosPrefix
#print axioms SectorLisp.X86.CoreStackPrefix.firstSpReturn
