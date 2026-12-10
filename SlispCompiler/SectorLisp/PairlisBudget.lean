import SectorLisp.AsmBinding
import SectorLisp.X86.HeapRep

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The original iterative Pairlis relation with an explicit nonempty-round
count. The lookup reads and both allocations are unchanged. Both directions
of equivalence below connect this resource witness to the existing semantics. -/
inductive PairlisCount : State → Ptr → Ptr → Ptr → State → Ptr → Nat → Prop where
  | nil (st arguments environment) :
      PairlisCount st (.atom 0) arguments environment st environment 0
  | binding {st st' parameters arguments environment p ps q qs result} {rounds : Nat} :
      Lisp.fetch st.heap parameters = some (p,ps) →
      Lisp.fetch st.heap arguments = some (q,qs) →
      PairlisCount (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment)
        ps qs (.cell (st.next+1)) st' result rounds →
      PairlisCount st parameters arguments environment st' result (rounds+1)

/-- Counting does not introduce new semantic successes. -/
theorem pairlis_of_count {st out : State} {parameters arguments environment result : Ptr} {rounds : Nat}
    (run : PairlisCount st parameters arguments environment out result rounds) :
    Pairlis st parameters arguments environment out result := by
  induction run with
  | nil st arguments environment => exact .nil st arguments environment
  | binding parameterCell argumentCell tail ih => exact .binding parameterCell argumentCell ih

/-- Every original finite semantic derivation has a count, independent of CPU
state, flags or any selected machine execution. -/
theorem pairlis_count_of_semantics {st out : State} {parameters arguments environment result : Ptr}
    (run : Pairlis st parameters arguments environment out result) :
    ∃ rounds, PairlisCount st parameters arguments environment out result rounds := by
  induction run with
  | nil st arguments environment => exact ⟨0,.nil st arguments environment⟩
  | binding parameterCell argumentCell tail ih =>
    obtain ⟨rounds,counted⟩ := ih
    exact ⟨rounds+1,.binding parameterCell argumentCell counted⟩

theorem pairlis_count_equivalent {st out : State} {parameters arguments environment result : Ptr} :
    Pairlis st parameters arguments environment out result ↔
      ∃ rounds, PairlisCount st parameters arguments environment out result rounds :=
  ⟨pairlis_count_of_semantics,fun ⟨_,run⟩ => pairlis_of_count run⟩

/-- Each actual binding profile operation allocates two cells. This frontier
identity supplies the intermediate capacity bounds for the machine induction. -/
theorem pairlis_count_frontier {st out : State} {parameters arguments environment result : Ptr}
    {rounds : Nat} (run : PairlisCount st parameters arguments environment out result rounds) :
    out.next = st.next+2*rounds := by
  induction run with
  | nil st arguments environment => rfl
  | @binding st st' parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    change st'.next = st.next+2+2*rounds at ih
    change st'.next = st.next+2*(rounds+1)
    omega

/-- Original cells retain their encoded identities across every counted
binding operation; the proof is reused from the original Pairlis profile. -/
theorem pairlis_count_old_frame {st out : State} {parameters arguments environment result : Ptr}
    {rounds : Nat} (run : PairlisCount st parameters arguments environment out result rounds) :
    st.next ≤ out.next ∧ OldAgree st.heap out.heap st.next :=
  pairlis_old_frame (pairlis_of_count run)

/-- The new environment pointer at each binding is bounded by its actual two
allocations. Initial environments retain the source pointer bound in the NIL
case; no representation conclusion is a constructor premise. -/
theorem pairlis_count_result_bound {st out : State} {parameters arguments environment result : Ptr}
    {rounds : Nat} (run : PairlisCount st parameters arguments environment out result rounds)
    (environmentBound : X86.PtrInHeap st.next environment) :
    X86.PtrInHeap out.next result := by
  revert environmentBound
  induction run with
  | nil st arguments environment => intro bound; exact bound
  | @binding st st' parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro _
    apply ih
    change st.next+1 < st.next+2
    omega

/-- A bounded final frontier supplies room for the current two allocations
on every nonempty counted derivation. This does not restrict valid runs by a
chosen recursion limit. -/
theorem pairlis_count_nonempty_room {st out : State} {parameters arguments environment result : Ptr}
    {rounds : Nat} (run : PairlisCount st parameters arguments environment out result (rounds+1))
    (finalCapacity : out.next < 8192) : st.next+2 < 8192 := by
  have frontier := pairlis_count_frontier run
  omega

/-- Arithmetic budget for the later machine theorem: 25 instructions per
nonempty round and two for the final TEST/JZ continuation. This definition is
not itself a machine execution or termination theorem. -/
def pairlisInstructionCount (rounds : Nat) : Nat := 25*rounds+2

theorem pairlis_instruction_count_succ (rounds : Nat) :
    pairlisInstructionCount (rounds+1) = 25+pairlisInstructionCount rounds := by
  unfold pairlisInstructionCount
  omega

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.pairlis_of_count
#print axioms SectorLisp.AssemblyLisp.pairlis_count_of_semantics
#print axioms SectorLisp.AssemblyLisp.pairlis_count_equivalent
#print axioms SectorLisp.AssemblyLisp.pairlis_count_frontier
#print axioms SectorLisp.AssemblyLisp.pairlis_count_old_frame
#print axioms SectorLisp.AssemblyLisp.pairlis_count_result_bound
#print axioms SectorLisp.AssemblyLisp.pairlis_count_nonempty_room
#print axioms SectorLisp.AssemblyLisp.pairlis_instruction_count_succ
