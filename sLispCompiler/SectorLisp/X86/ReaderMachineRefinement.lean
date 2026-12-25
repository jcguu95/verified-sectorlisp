import SectorLisp.X86.ReaderMachineSimpleBranches
import SectorLisp.X86.ReaderMachineConsBranch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

macro "reader_machine_realization_branches" environment:term : tactic => `(tactic| (
  next =>
    intro st result out value events budget observed objectCertificate objectIH
    exact read_machine_token_realizes $environment observed objectCertificate objectIH
  next =>
    intro st token different nonempty
    exact object_machine_atom_realizes different nonempty
  next =>
    intro st out value events budget listCertificate listIH
    exact object_machine_list_realizes listCertificate listIH
  next =>
    intro st result observed closing
    exact list_machine_nil_realizes $environment observed closing
  next =>
    intro st result headState tailState head tail headEvents tailEvents headBudget tailBudget
      observed nonclosing headCertificate tailCertificate headIH tailIH
    exact list_machine_cons_realizes $environment observed nonclosing headCertificate tailCertificate headIH tailIH
))

/-- Finite successful READ semantics with its explicit stack certificate
constructs the fixed machine's182 execution at every represented original
entry satisfying whole resource and spare-memory conditions. Mutual induction
discharges every object/list child execution: no successful machine recursion,
post-CALL RAM or token outcome is an extra hypothesis. This is a conditional
forward refinement, not arbitrary reader termination or backward refinement. -/
theorem read_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value events budget) :
    ReadMachineRealizes reader output value events budget := by
  refine AssemblyReader.ReadStack.rec
    (motive_1 := fun input output value events budget _ => ReadMachineRealizes input output value events budget)
    (motive_2 := fun token input output value events budget _ => ObjectMachineRealizes token input output value events budget)
    (motive_3 := fun input output value events budget _ => ListMachineRealizes input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_machine_realization_branches environment

/-- Prepared GetObject185 forward refinement with all recursive list
obligations proved by the same mutual induction and actual caller frames. -/
theorem object_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {token : List Byte} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ObjectStack readerMachineContext token reader output value events budget) :
    ObjectMachineRealizes token reader output value events budget := by
  refine AssemblyReader.ObjectStack.rec
    (motive_1 := fun input output value events budget _ => ReadMachineRealizes input output value events budget)
    (motive_2 := fun token input output value events budget _ => ObjectMachineRealizes token input output value events budget)
    (motive_3 := fun input output value events budget _ => ListMachineRealizes input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_machine_realization_branches environment

/-- GetList288 forward refinement for both closing NIL and allocating cons.
The common post preserves BX and exact caller/control frames; CX is governed
by the resulting heap representation and is allowed to change on allocation. -/
theorem list_stack_machine_forward {reader output : AssemblyReader.ReaderState}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget) :
    ListMachineRealizes reader output value events budget := by
  refine AssemblyReader.ListStack.rec
    (motive_1 := fun input output value events budget _ => ReadMachineRealizes input output value events budget)
    (motive_2 := fun token input output value events budget _ => ObjectMachineRealizes token input output value events budget)
    (motive_3 := fun input output value events budget _ => ListMachineRealizes input output value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_machine_realization_branches environment

end SectorLisp.X86

#print axioms SectorLisp.X86.read_stack_machine_forward
#print axioms SectorLisp.X86.object_stack_machine_forward
#print axioms SectorLisp.X86.list_stack_machine_forward
