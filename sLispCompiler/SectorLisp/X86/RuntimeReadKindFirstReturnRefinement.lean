import SectorLisp.X86.RuntimeReadFirstReturnRefinement
import SectorLisp.X86.RuntimeBudgetResources

namespace SectorLisp.X86

open AssemblyConcrete

/-- The remaining general reader backward theorem, uniformly over every
finite semantic ReadStack certificate and actual initial entry/observation.
This is an explicit unproved induction duty, not an environment axiom or a
chosen successful endpoint. Evaluator recursion is discharged separately. -/
def ReaderUniformObservedRefinement (limit : Nat) : Prop :=
  ∀ {input output : AssemblyReader.ReaderState} {value : Ptr}
    {events : List BiosEvent} {budget : Nat},
    AssemblyReader.ReadStack readerMachineContext input output value events budget →
      ReaderReadObservedGoal input output limit budget value events

private theorem read_kind_first_return_symbol {symbol : Nat}
    (kind : AssemblyLisp.builtinKind symbol=.read) : symbol=23 := by
  unfold AssemblyLisp.builtinKind at kind
  split at kind
  · cases kind
  · split at kind
    · cases kind
    · split at kind
      · cases kind
      · split at kind
        · assumption
        · split at kind
          · cases kind
          · split at kind
            · cases kind
            · split at kind <;> cases kind

/-- READ's semantic fitting certificate fixes the final reader metadata.
Each common initial invariant supplies namespace conditions; pure READ bounds
supply heap/finish/scratch. Those conditions derive whole reader resources
inside the original uniform quantifier. Actual dispatch and firmware forward
execution prove the Apply first return, using the still-open uniform reader
backward theorem to certify that first stop. No post or child state is input. -/
theorem runtime_apply_read_first_return_refines_of_reader
    (firmware : ReaderFirmwareEnvironment) {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {policy : StackPolicy} {input output : RuntimeEvalState}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (fits : ReadStackFits policy readerMachineContext input arguments first environment output result events)
    (bounds : RuntimeReadLocalBounds input output limit) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment result events ∧
    RuntimeApplyObservedGoal input output limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment result events := by
  obtain ⟨budget,certificate,bounded⟩ := fits
  cases certificate with
  | realized source read =>
    refine ⟨?_,?_⟩
    · intro before parent invariant
      have requirements := runtime_read_local_resources_of_bounds invariant bounds rfl
      exact runtime_apply_read_first_return_of_uniform_reader firmware parent invariant read bounded
        fetched requirements (readerBackward read)
    · intro before parent invariant count actual next actualEvents observed
      have requirements := runtime_read_local_resources_of_bounds invariant bounds rfl
      obtain ⟨post,spare,eventSound,worldSound,cpu,bios,meaning⟩ :=
        runtime_apply_read_observed_of_uniform_reader parent read bounded fetched requirements
          (readerBackward read) observed
      exact ⟨post,spare,eventSound,worldSound,cpu,bios⟩

/-- The READ constructor's actual builtinKind forces raw atom23. The paired
common goals use precisely its policy allowance, finite stack fit and pure
local bounds. The only remaining machine theorem is general reader backward;
no evaluator child completion or branch correctness oracle is supplied. -/
theorem runtime_apply_read_kind_first_return_refines_of_reader
    (firmware : ReaderFirmwareEnvironment) {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {policy : StackPolicy} {input output : RuntimeEvalState} {symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (fits : ReadStackFits policy readerMachineContext input arguments first environment output result events)
    (bounds : RuntimeReadLocalBounds input output limit) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 (policy.readReserve input arguments))
      (.atom symbol) arguments environment result events ∧
    RuntimeApplyObservedGoal input output limit (max 16 (policy.readReserve input arguments))
      (.atom symbol) arguments environment result events := by
  have symbolEq := read_kind_first_return_symbol kind
  subst symbol
  exact runtime_apply_read_first_return_refines_of_reader firmware readerBackward fetched fits bounds

end SectorLisp.X86

#print axioms SectorLisp.X86.ReaderUniformObservedRefinement
#print axioms SectorLisp.X86.runtime_apply_read_first_return_refines_of_reader
#print axioms SectorLisp.X86.runtime_apply_read_kind_first_return_refines_of_reader
