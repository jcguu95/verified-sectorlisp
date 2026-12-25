import SectorLisp.AssemblyRead

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Local allowance for reader/token/Intern subroutine resources. Its use as a
machine bound must be discharged by those routine proofs in the final mutual
refinement; the semantic certificate alone does not prove machine stack use. -/
def localStackAllowance : Nat := 16

def readStackBudget (objectBudget : Nat) : Nat := max localStackAllowance objectBudget

def listStackBudget (headBudget tailBudget : Nat) : Nat :=
  max localStackAllowance (max (2+headBudget) (4+tailBudget))

mutual
  /-- A resource certificate paired with precisely the existing finite READ
  semantics. It specifies a candidate stack budget, not a machine execution. -/
  inductive ReadStack (context : ReaderContext) : ReaderState → ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | token {st result out value events budget} :
        X86.scanToken st.pending [] st.eval.world.keys=some result →
        ObjectStack context result.token (scanState context st result) out value events budget →
        ReadStack context st out value (scanEvents context st result++events) (readStackBudget budget)

  inductive ObjectStack (context : ReaderContext) :
      List X86.Byte → ReaderState → ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | atom {st token} : token≠[BitVec.ofNat 8 40] → token≠[] →
        ObjectStack context token st (internState st token)
          (.atom (X86.internName token st.records st.finish).symbol) [] localStackAllowance
    | list {st out value events budget} : ListStack context st out value events budget →
        ObjectStack context [BitVec.ofNat 8 40] st out value events budget

  inductive ListStack (context : ReaderContext) : ReaderState → ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil {st result} : X86.scanToken st.pending [] st.eval.world.keys=some result →
        result.token=[BitVec.ofNat 8 41] →
        ListStack context st (scanState context st result) (.atom 0) (scanEvents context st result) localStackAllowance
    | cons {st result headState tailState head tail headEvents tailEvents headBudget tailBudget} :
        X86.scanToken st.pending [] st.eval.world.keys=some result → result.token≠[BitVec.ofNat 8 41] →
        ObjectStack context result.token (scanState context st result) headState head headEvents headBudget →
        ListStack context headState tailState tail tailEvents tailBudget →
        ListStack context st (allocState tailState head tail) (.cell tailState.eval.data.next)
          (scanEvents context st result++headEvents++tailEvents) (listStackBudget headBudget tailBudget)
end

macro "reader_stack_exists_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    obtain ⟨budget,certificate⟩ := objectIH
    exact ⟨readStackBudget budget,ReadStack.token observed certificate⟩
  next =>
    intro st token different nonempty
    exact ⟨localStackAllowance,ObjectStack.atom different nonempty⟩
  next =>
    intro st out value events listRun listIH
    obtain ⟨budget,certificate⟩ := listIH
    exact ⟨budget,ObjectStack.list certificate⟩
  next =>
    intro st result observed closing
    exact ⟨localStackAllowance,ListStack.nil observed closing⟩
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    obtain ⟨headBudget,headCertificate⟩ := headIH
    obtain ⟨tailBudget,tailCertificate⟩ := tailIH
    exact ⟨listStackBudget headBudget tailBudget,ListStack.cons observed nonclosing headCertificate tailCertificate⟩
))

/-- Every finite semantic derivation has a finite resource certificate.
This supplies no actual interpreter termination or firmware behavior. -/
theorem read_stack_exists {context : ReaderContext} {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (run : Read context st out value events) : ∃ budget, ReadStack context st out value events budget := by
  refine Read.rec
    (motive_1 := fun st out value events _ => ∃ budget,ReadStack context st out value events budget)
    (motive_2 := fun token st out value events _ => ∃ budget,ObjectStack context token st out value events budget)
    (motive_3 := fun st out value events _ => ∃ budget,ListStack context st out value events budget)
    ?_ ?_ ?_ ?_ ?_ run
  reader_stack_exists_branches

theorem object_stack_exists {context : ReaderContext} {token : List X86.Byte} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadObject context token st out value events) :
    ∃ budget,ObjectStack context token st out value events budget := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ => ∃ budget,ReadStack context st out value events budget)
    (motive_2 := fun token st out value events _ => ∃ budget,ObjectStack context token st out value events budget)
    (motive_3 := fun st out value events _ => ∃ budget,ListStack context st out value events budget)
    ?_ ?_ ?_ ?_ ?_ run
  reader_stack_exists_branches

theorem list_stack_exists {context : ReaderContext} {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (run : ReadList context st out value events) : ∃ budget,ListStack context st out value events budget := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ => ∃ budget,ReadStack context st out value events budget)
    (motive_2 := fun token st out value events _ => ∃ budget,ObjectStack context token st out value events budget)
    (motive_3 := fun st out value events _ => ∃ budget,ListStack context st out value events budget)
    ?_ ?_ ?_ ?_ ?_ run
  reader_stack_exists_branches

macro "reader_stack_semantics_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events budget observed objectRun objectIH
    exact Read.token observed objectIH
  next =>
    intro st token different nonempty
    exact ReadObject.atom different nonempty
  next =>
    intro st out value events budget listRun listIH
    exact ReadObject.list listIH
  next =>
    intro st result observed closing
    exact ReadList.nil observed closing
  next =>
    intro st result headState tailState head tail headEvents tailEvents headBudget tailBudget observed nonclosing headRun tailRun headIH tailIH
    exact ReadList.cons observed nonclosing headIH tailIH
))

theorem read_stack_semantics {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ReadStack context st out value events budget) :
    Read context st out value events := by
  refine ReadStack.rec
    (motive_1 := fun st out value events budget _ => Read context st out value events)
    (motive_2 := fun token st out value events budget _ => ReadObject context token st out value events)
    (motive_3 := fun st out value events budget _ => ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_semantics_branches

theorem object_stack_semantics {context : ReaderContext} {token : List X86.Byte} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ObjectStack context token st out value events budget) :
    ReadObject context token st out value events := by
  refine ObjectStack.rec
    (motive_1 := fun st out value events budget _ => Read context st out value events)
    (motive_2 := fun token st out value events budget _ => ReadObject context token st out value events)
    (motive_3 := fun st out value events budget _ => ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_semantics_branches

theorem list_stack_semantics {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ListStack context st out value events budget) :
    ReadList context st out value events := by
  refine ListStack.rec
    (motive_1 := fun st out value events budget _ => Read context st out value events)
    (motive_2 := fun token st out value events budget _ => ReadObject context token st out value events)
    (motive_3 := fun st out value events budget _ => ReadList context st out value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_semantics_branches

theorem list_stack_budget_bounds (headBudget tailBudget : Nat) :
    localStackAllowance≤listStackBudget headBudget tailBudget ∧
      2+headBudget≤listStackBudget headBudget tailBudget ∧
      4+tailBudget≤listStackBudget headBudget tailBudget := by
  exact ⟨Nat.le_max_left localStackAllowance (max (2+headBudget) (4+tailBudget)),
    Nat.le_trans (Nat.le_max_left (2+headBudget) (4+tailBudget))
      (Nat.le_max_right localStackAllowance (max (2+headBudget) (4+tailBudget))),
    Nat.le_trans (Nat.le_max_right (2+headBudget) (4+tailBudget))
      (Nat.le_max_right localStackAllowance (max (2+headBudget) (4+tailBudget)))⟩

macro "reader_stack_local_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events budget observed objectRun objectIH
    exact Nat.le_max_left localStackAllowance budget
  next =>
    intro st token different nonempty
    exact Nat.le_refl localStackAllowance
  next =>
    intro st out value events budget listRun listIH
    exact listIH
  next =>
    intro st result observed closing
    exact Nat.le_refl localStackAllowance
  next =>
    intro st result headState tailState head tail headEvents tailEvents headBudget tailBudget observed nonclosing headRun tailRun headIH tailIH
    exact (list_stack_budget_bounds headBudget tailBudget).1
))

theorem read_stack_local {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ReadStack context st out value events budget) :
    localStackAllowance≤budget := by
  refine ReadStack.rec
    (motive_1 := fun st out value events budget _ => localStackAllowance≤budget)
    (motive_2 := fun token st out value events budget _ => localStackAllowance≤budget)
    (motive_3 := fun st out value events budget _ => localStackAllowance≤budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_local_branches

theorem object_stack_local {context : ReaderContext} {token : List X86.Byte} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ObjectStack context token st out value events budget) :
    localStackAllowance≤budget := by
  refine ObjectStack.rec
    (motive_1 := fun st out value events budget _ => localStackAllowance≤budget)
    (motive_2 := fun token st out value events budget _ => localStackAllowance≤budget)
    (motive_3 := fun st out value events budget _ => localStackAllowance≤budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_local_branches

theorem list_stack_local {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} {budget : Nat} (certificate : ListStack context st out value events budget) :
    localStackAllowance≤budget := by
  refine ListStack.rec
    (motive_1 := fun st out value events budget _ => localStackAllowance≤budget)
    (motive_2 := fun token st out value events budget _ => localStackAllowance≤budget)
    (motive_3 := fun st out value events budget _ => localStackAllowance≤budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_stack_local_branches

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.read_stack_exists
#print axioms SectorLisp.AssemblyReader.object_stack_exists
#print axioms SectorLisp.AssemblyReader.list_stack_exists
#print axioms SectorLisp.AssemblyReader.read_stack_semantics
#print axioms SectorLisp.AssemblyReader.object_stack_semantics
#print axioms SectorLisp.AssemblyReader.list_stack_semantics
#print axioms SectorLisp.AssemblyReader.list_stack_budget_bounds

#print axioms SectorLisp.AssemblyReader.read_stack_local
#print axioms SectorLisp.AssemblyReader.object_stack_local
#print axioms SectorLisp.AssemblyReader.list_stack_local
