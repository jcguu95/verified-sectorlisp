import SectorLisp.X86.RuntimeReadObservedEntry
import SectorLisp.X86.RuntimeUniformIoBios
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Uniform READ182 observed-return induction motive. All machine entries,
initial BIOS worlds, observed counts, endpoints and actual effects are
universally quantified. WholeResources and spare bytes concern only the
initial represented entry. Full reader post, final spare and exact effects
are conclusions. Proving this motive by the reader mutual backward induction
remains OPEN; it is not an endpoint/count/completion resource oracle. -/
def ReaderReadObservedGoal (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 182 →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next result ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents

/-- Actual11 READ dispatch supplies the uniform reader IH's real entry and
same observed suffix. Its unchanged SP transports the original first-stop
boundary. Semantic finite ReadStack supplies the heap frame for the full
original Apply post; the returned reader representation supplies runtime
names/cache and final spare. General reader backward remains the uniform IH.
The owner must integrate the immutable r320 eleven-step READ entry repair
before Lean validation of the current-first dependency closure. -/
theorem runtime_apply_read_observed_of_uniform_reader
    {policy : StackPolicy} {input : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {before actual : State} {limit budget count : Nat}
    {arguments first rest environment result : Ptr} {events actualEvents : List BiosEvent} {next : BiosWorld}
    (parent : RuntimeApplyEntry input before limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment)
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput input) finalReader result events budget)
    (fits : budget≤policy.readReserve input arguments)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources input finalReader limit)
    (readerObserved : ReaderReadObservedGoal (readerInput input) finalReader limit budget result events)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    ApplyProcedurePost input.eval finalReader.eval before actual result ∧
      RuntimeSpareRep (readerOutput finalReader) actual limit ∧
      actualEvents=events ∧ next=finalReader.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧
      AssemblyConcrete.Apply readerMachineContext ⟨0,2⟩ input (.atom 23) arguments environment
        (readerOutput finalReader) result events := by
  have allowanceFits : budget≤max 16 (policy.readReserve input arguments) :=
    Nat.le_trans fits (Nat.le_max_right _ _)
  have originalWhole := runtime_call_reader_whole_resources parent.toRuntimeCallPre requirements
  obtain ⟨auxiliary,remaining,cost,tail,entryPost,entry,entryRep,entrySpare,entryRoom,stack⟩ :=
    runtime_apply_read_observed_entry parent fetched observed
  let child := readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary before)))
  have childWhole : AssemblyReader.ReaderWholeResources (readerInput input) finalReader
      (child.regs .sp).toNat budget limit := by
    dsimp only [child]
    rw [stack]
    exact reader_whole_resources_smaller originalWhole allowanceFits
  have childObserved : BiosExecutionUntil (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual input.eval.world next actualEvents := by
    simpa only [child,stack] using tail
  obtain ⟨readerPost,finalSpare,eventSound,worldSound,childCpu,childBios⟩ :=
    readerObserved child input.eval.world childWhole entrySpare entry remaining actual next actualEvents childObserved
  have semantics := AssemblyReader.read_stack_semantics certificate
  have calleePost := reader_read_apply_post semantics readerPost
  have post := apply_tail_apply_post_compose entryPost.frame calleePost parent.room.upper
  have finalRep : AssemblyReaderRep finalReader actual finalReader.eval.world := by
    rw [←worldSound]
    exact readerPost.representation
  have spare := runtime_spare_from_reader finalRep finalSpare
  have effect : ReadEffect readerMachineContext input arguments first environment
      (readerOutput finalReader) result events := ReadEffect.realized fetched semantics
  exact ⟨post,spare,eventSound,worldSound,bios_until_steps observed,bios_until_raw observed,
    AssemblyConcrete.Apply.read (by decide) fetched effect⟩

/-- One genuinely uniform reader observed IH lifts to the common Apply
observed target at its exact policy max16/readReserve allowance. Reader
backward itself is still unproved; no full Apply post is supplied as input. -/
theorem runtime_apply_read_observed_goal_of_uniform_reader
    {policy : StackPolicy} {input : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {limit budget : Nat} {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput input) finalReader result events budget)
    (fits : budget≤policy.readReserve input arguments)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources input finalReader limit)
    (readerObserved : ReaderReadObservedGoal (readerInput input) finalReader limit budget result events) :
    RuntimeApplyObservedGoal input (readerOutput finalReader) limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment result events := by
  intro before parent invariant count actual next actualEvents observed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios,meaning⟩ :=
    runtime_apply_read_observed_of_uniform_reader parent certificate fits fetched requirements readerObserved observed
  exact ⟨post,spare,eventSound,worldSound,cpu,bios⟩

/-- Independent reader firmware supply/preservation and finite ReadStack
construct a real complete Apply execution. Operational first-stop extraction
then selects its actual prefix, whose full post and exact effects follow from
the new parent observed theorem and uniform reader backward IH. Only BIOS
relations receive world/event rewrites. The reader backward duty remains OPEN. -/
theorem runtime_apply_read_first_return_of_uniform_reader (firmware : ReaderFirmwareEnvironment)
    {policy : StackPolicy} {input : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {before : State} {limit budget : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput input) finalReader result events budget)
    (fits : budget≤policy.readReserve input arguments)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources input finalReader limit)
    (readerObserved : ReaderReadObservedGoal (readerInput input) finalReader limit budget result events) :
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world finalReader.eval.world events ∧
      ApplyProcedurePost input.eval finalReader.eval before actual result ∧
      RuntimeSpareRep (readerOutput finalReader) actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world finalReader.eval.world events := by
  have allowanceFits : budget≤max 16 (policy.readReserve input arguments) :=
    Nat.le_trans fits (Nat.le_max_right _ _)
  obtain ⟨completeCount,out,completeBios,completePost,completeSpare,meaning⟩ :=
    apply_uniform_runtime_read_bios (printContext := ⟨0,2⟩) firmware parent certificate allowanceFits fetched requirements
  have crossed : (before.regs .sp).toNat<(out.regs .sp).toNat := by
    rw [completePost.stack]
    change (before.regs .sp).toNat <
      ((before.regs .sp).toNat + 2) % 65536
    have upper := parent.room.upper
    have noWrap : (before.regs .sp).toNat + 2 < 65536 := by omega
    rw [Nat.mod_eq_of_lt noWrap]
    omega
  obtain ⟨count,actual,next,actualEvents,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current => (before.regs .sp).toNat < (current.regs .sp).toNat)
      completeBios crossed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    runtime_apply_read_observed_goal_of_uniform_reader certificate fits fetched requirements readerObserved
      before parent invariant count actual next actualEvents first
  rw [worldSound,eventSound] at first bios
  exact ⟨count,actual,first,post,spare,cpu,bios⟩

/-- Constructive first-return existence shares the exact original resources
with the observed goal. Independent forward firmware proves existence; the
still-open uniform reader backward IH certifies the extracted first stop. -/
theorem runtime_apply_read_first_return_goal_of_uniform_reader (firmware : ReaderFirmwareEnvironment)
    {policy : StackPolicy} {input : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {limit budget : Nat} {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput input) finalReader result events budget)
    (fits : budget≤policy.readReserve input arguments)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources input finalReader limit)
    (readerObserved : ReaderReadObservedGoal (readerInput input) finalReader limit budget result events) :
    RuntimeApplyFirstReturnGoal input (readerOutput finalReader) limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment result events := by
  intro before parent invariant
  exact runtime_apply_read_first_return_of_uniform_reader firmware parent invariant certificate fits fetched requirements readerObserved

/-- Paired common READ Apply goals from one uniform reader observed IH and
independent firmware forward realization. This is conditional branch
composition; general reader backward and full evaluator/GC/binary remain OPEN. -/
theorem runtime_apply_read_first_return_refines_of_uniform_reader (firmware : ReaderFirmwareEnvironment)
    {policy : StackPolicy} {input : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {limit budget : Nat} {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput input) finalReader result events budget)
    (fits : budget≤policy.readReserve input arguments)
    (fetched : AssemblyLisp.fetch input.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources input finalReader limit)
    (readerObserved : ReaderReadObservedGoal (readerInput input) finalReader limit budget result events) :
    RuntimeApplyFirstReturnGoal input (readerOutput finalReader) limit (max 16 (policy.readReserve input arguments))
      (.atom 23) arguments environment result events ∧
      RuntimeApplyObservedGoal input (readerOutput finalReader) limit (max 16 (policy.readReserve input arguments))
        (.atom 23) arguments environment result events :=
  ⟨runtime_apply_read_first_return_goal_of_uniform_reader firmware certificate fits fetched requirements readerObserved,
    runtime_apply_read_observed_goal_of_uniform_reader certificate fits fetched requirements readerObserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.ReaderReadObservedGoal
#print axioms SectorLisp.X86.runtime_apply_read_observed_of_uniform_reader
#print axioms SectorLisp.X86.runtime_apply_read_observed_goal_of_uniform_reader
#print axioms SectorLisp.X86.runtime_apply_read_first_return_of_uniform_reader
#print axioms SectorLisp.X86.runtime_apply_read_first_return_goal_of_uniform_reader
#print axioms SectorLisp.X86.runtime_apply_read_first_return_refines_of_uniform_reader
