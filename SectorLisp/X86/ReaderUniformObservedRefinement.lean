import SectorLisp.X86.ReaderReadObservedPrefix
import SectorLisp.X86.ReaderObjectObservedRefinement
import SectorLisp.X86.ReaderListConsObservedRefinement
import SectorLisp.X86.RuntimeReadKindFirstReturnRefinement

namespace SectorLisp.X86

/-- Each child observed-return obligation is the actual mutual recursor IH.
The firmware contract supplies BIOS behavior, never child machine completion.
Read.token, Object.atom/list, and List.nil/cons use the real branch providers. -/
macro "reader_observed_refinement_branches(" firmware:term ")" : tactic => `(tactic| (
  next =>
    intro reader result output value events budget observed objectCertificate objectIH
    exact reader_read_token_stack_observed_goal $firmware observed objectCertificate objectIH
  next =>
    intro reader token different nonempty
    exact reader_object_atom_stack_observed_goal different nonempty
  next =>
    intro reader output value events budget listCertificate listIH
    exact reader_object_list_stack_observed_goal listCertificate listIH
  next =>
    intro reader result observed closing
    exact reader_list_nil_stack_observed_goal $firmware observed closing (Nat.le_refl _)
  next =>
    intro reader result headState tailState head tail headEvents tailEvents headBudget tailBudget
      observed nonclosing headCertificate tailCertificate headIH tailIH
    exact reader_list_cons_stack_observed_goal $firmware observed nonclosing headCertificate tailCertificate headIH tailIH
))

/-- Full READ observed-return refinement for every finite original resource
certificate. All recursive machine obligations are discharged by the mutual
induction, with original states, budgets, effects and strict return boundary. -/
theorem reader_read_stack_observed_refinement (firmware : ReaderFirmwareEnvironment)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ReadStack readerMachineContext input output value events budget) :
    ReaderReadObservedGoal input output limit budget value events := by
  refine AssemblyReader.ReadStack.rec
    (motive_1 := fun input output value events budget _ => ReaderReadObservedGoal input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => ReaderObjectObservedGoal token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => ReaderListObservedGoal input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_observed_refinement_branches(firmware)

/-- Prepared Object185 shares the same mutual proof, so list head calls do
not assume a completed READ182 execution or rescan their prepared token. -/
theorem reader_object_stack_observed_refinement (firmware : ReaderFirmwareEnvironment)
    {token : List Byte} {input output : AssemblyReader.ReaderState} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ObjectStack readerMachineContext token input output value events budget) :
    ReaderObjectObservedGoal token input output limit budget value events := by
  refine AssemblyReader.ObjectStack.rec
    (motive_1 := fun input output value events budget _ => ReaderReadObservedGoal input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => ReaderObjectObservedGoal token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => ReaderListObservedGoal input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_observed_refinement_branches(firmware)

/-- General GetList288 observed refinement, including nonempty recursive
head/tail execution, complete caller RAM and the final allocation/spare post. -/
theorem reader_list_stack_observed_refinement (firmware : ReaderFirmwareEnvironment)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext input output value events budget) :
    ReaderListObservedGoal input output limit budget value events := by
  refine AssemblyReader.ListStack.rec
    (motive_1 := fun input output value events budget _ => ReaderReadObservedGoal input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => ReaderObjectObservedGoal token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => ReaderListObservedGoal input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_observed_refinement_branches(firmware)

/-- The exact uniform reader obligation used by the evaluator is obtained
from the mutual proof; it is no longer an input machine-correctness oracle.
This source remains uncompiled until the owner verifies its actual closure. -/
theorem reader_uniform_observed_refinement (firmware : ReaderFirmwareEnvironment) (limit : Nat) :
    ReaderUniformObservedRefinement limit := by
  intro input output value events budget certificate
  exact reader_read_stack_observed_refinement firmware certificate

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_read_stack_observed_refinement
#print axioms SectorLisp.X86.reader_object_stack_observed_refinement
#print axioms SectorLisp.X86.reader_list_stack_observed_refinement
#print axioms SectorLisp.X86.reader_uniform_observed_refinement
