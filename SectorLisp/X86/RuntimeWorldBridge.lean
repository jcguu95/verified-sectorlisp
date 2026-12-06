import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Every admitted proper prefix decodes as an ordinary interpreter opcode.
This is an instruction-coverage obligation, not an assumed semantic result,
world frame, physical firmware property, or proof of dynamic reachability. -/
def RuntimePrefixDecoded (count : Nat) (before : State) : Prop :=
  ∀ consumed middle, consumed < count →
    ArchitectureCore.Steps consumed before middle →
    ∃ instruction length, RuntimeCore.decode (fetch middle) = some (instruction,length)

/-- Recover the ordinary CPU trace from the extended architecture using its
actual prefix decode certificates. Undefined AF choices remain unrestricted. -/
theorem architecture_runtime_trace {count : Nat} {before out : State}
    (run : ArchitectureCore.Steps count before out) :
    RuntimePrefixDecoded count before → RuntimeCore.Steps count before out := by
  induction run with
  | zero before =>
    intro covered
    exact .zero before
  | @succ n before middle out first tail ih =>
    intro covered
    obtain ⟨instruction,length,decoded⟩ := covered 0 before (by omega) (.zero before)
    have ordinary := ArchitectureCore.base_step_restrict decoded first
    have remaining : RuntimePrefixDecoded n middle := by
      intro consumed reached bounded prefixRun
      exact covered (consumed+1) reached (by omega) (.succ first prefixRun)
    exact .succ ordinary (ih remaining)

/-- Ordinary decoded execution has an actual empty-event BIOS execution at
the identical instruction count. Concrete procedure proofs must supply the
coverage premise; arbitrary architecture traces are not treated as world-free. -/
theorem architecture_runtime_world {count : Nat} {before out : State}
    (run : ArchitectureCore.Steps count before out)
    (covered : RuntimePrefixDecoded count before) (world : BiosWorld) :
    BiosExecution count before out world world [] :=
  bios_execution_base_steps (architecture_runtime_trace run covered) world

private theorem runtime_world_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

/-- Prefix coverage composes for every actual intermediate state. The second
coverage obligation is uniform over admitted first traces, so a canonical
witness or selected AF cannot silently stand in for other executions. -/
theorem runtime_prefix_decoded_append {n m : Nat} {before : State}
    (first : RuntimePrefixDecoded n before)
    (second : ∀ middle, ArchitectureCore.Steps n before middle → RuntimePrefixDecoded m middle) :
    RuntimePrefixDecoded (n+m) before := by
  intro consumed reached bounded prefixRun
  by_cases inside : consumed < n
  · exact first consumed reached inside prefixRun
  · have arithmetic : consumed = n+(consumed-n) := by omega
    have indexed : ArchitectureCore.Steps (n+(consumed-n)) before reached := by
      rw [← arithmetic]
      exact prefixRun
    obtain ⟨middle,actualFirst,actualSecond⟩ := runtime_world_split indexed
    exact second middle actualFirst (consumed-n) reached (by omega) actualSecond

end SectorLisp.X86

#print axioms SectorLisp.X86.architecture_runtime_trace
#print axioms SectorLisp.X86.architecture_runtime_world
#print axioms SectorLisp.X86.runtime_prefix_decoded_append
