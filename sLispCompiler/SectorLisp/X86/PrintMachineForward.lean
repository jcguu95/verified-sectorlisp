import SectorLisp.X86.PrintHeadExecution
import SectorLisp.X86.PrintAtomReturn
import SectorLisp.X86.PrintCellEntry
import SectorLisp.X86.PrintListNilCompletion
import SectorLisp.X86.PrintListConsCompletion
import SectorLisp.X86.PrintListDottedCompletion

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

/-- Counted specialization of the atom constructor of the mutual object/list
machine theorem.  Besides its exact `2+nameCount` execution length, it keeps
the dependent name-loop certificate that the legacy mutual motive erases. -/
def PrintObjectAtomMachineCountedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (offset : Nat) (name : List Byte) (registers : PrintRegisters) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names 8 before →
    before.ip=170 → before.regs .si=encodePtr (.atom offset) →
    PtrInHeap semantic.data.next (.atom offset) → printRegistersOf before=registers →
    ∃ nameCount out after,
      PrintNameCountedCertificate context false name
        (printPointerDispatch false before) out world after nameCount ∧
      BiosExecution (2+nameCount) before out world after
        ((nameRequests context name).map BiosEvent.teletype) ∧
      PrintReturnPost context 8 (nameRegisters name registers) (nameRequests context name)
        before out world after ∧ MachineHeap out semantic.data.heap semantic.data.next

/-- The atom base case already satisfies the counted specialization without
assuming a successful child run. -/
theorem print_object_atom_machine_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {offset : Nat} {name : List Byte} {registers : PrintRegisters}
    (lookup : names offset=some name) (nonzero : ∀ byte ∈ name, byte ≠ 0) :
    PrintObjectAtomMachineCountedGoal context semantic names offset name registers := by
  intro before world resources entry source bounded initial
  have named := resources.symbols offset name lookup
  have lower : 520≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨nameCount,out,after,certificate,cpu,bios,post,heap⟩ :=
    print_atom_return_execution_counted environment (world := world) resources.heap resources.code
      entry resources.cs resources.ss resources.direction lower resources.upper resources.context
      named.1 source named.2 false false false
  refine ⟨nameCount,out,after,certificate,bios,?_,heap⟩
  simpa only [initial] using post

/-- Erasing an exact object run recovers the legacy existential API. -/
theorem PrintObjectMachineCountedGoal.erase
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (counted : PrintObjectMachineCountedGoal context semantic names pointer
      registers outRegisters requests reserve) :
    PrintObjectMachineGoal context semantic names pointer registers outRegisters requests reserve := by
  intro before world resources entry source bounded initial
  obtain ⟨count,out,after,certificate⟩ := counted before world resources entry source bounded initial
  exact ⟨count,out,after,certificate.2.1,certificate.2.2.1,certificate.2.2.2⟩

/-- Erasing the exact run certificate recovers the legacy existential list
goal without choosing a count independently of the initial machine/world. -/
theorem PrintListMachineCountedGoal.erase
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (counted : PrintListMachineCountedGoal context semantic names address marker
      registers outRegisters requests reserve) :
    PrintListMachineGoal context semantic names address marker registers outRegisters requests reserve := by
  intro before world resources entry source bounded readAl sameDx
  obtain ⟨count,out,after,certificate⟩ := counted before world resources entry source bounded readAl sameDx
  exact ⟨count,out,after,certificate.2.1,certificate.2.2.1,certificate.2.2.2⟩

private theorem architectureSteps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle)
    (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using second
  | succ step tail ih =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ArchitectureCore.Steps.succ step (ih second)

macro "print_machine_counted_forward_branches" environment:term : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero before world resources entry source bounded initial
    obtain ⟨nameCount,out,after,nameCertificate,bios,post,heap⟩ :=
      print_object_atom_machine_counted $environment lookup nonzero
        before world resources entry source bounded initial
    exact ⟨2+nameCount,out,after,bios_execution_steps bios,bios,post,heap⟩
  next =>
    intro address registers outRegisters requests reserve list listIH before world resources entry source bounded initial
    have prefixRun := print_cell_entry_resources resources entry bounded source false world
    have entryPost := prefixRun.2.2.1
    have dx := prefixRun.2.2.2.2.2.trans (congrArg PrintRegisters.dx initial)
    obtain ⟨count,out,after,certificate⟩ := listIH (printCellListEntry false before) world
      prefixRun.2.2.2.1 entryPost.entry prefixRun.2.2.2.2.1 bounded entryPost.marker dx
    have cpu : ArchitectureCore.Steps (3+count) before out :=
      architectureSteps_append prefixRun.1 certificate.1
    have run : BiosExecution (3+count) before out world after (requests.map BiosEvent.teletype) := by
      simpa only [List.nil_append] using bios_execution_append prefixRun.2.1 certificate.2.1
    exact ⟨3+count,out,after,cpu,run,print_cell_list_return entryPost certificate.2.2.1,
      certificate.2.2.2⟩
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
      before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    obtain ⟨head⟩ :=
      print_head_execution_counted $environment (world := world) resources fetched entry source readAl sameDx minimum
        (by omega) printedIH false
    obtain ⟨closeFirmware,out,after,cpu,bios,post,heap⟩ :=
      print_list_nil_completion_counted $environment resources head.bios head.post head.heap minimum (by omega) false false
    refine ⟨(((3+(1+head.firmware.count))+head.childCount)+5)+
      (closeFirmware.firmwareCount+9),out,after,?_⟩
    exact ⟨cpu,by simpa only [properListRequests,readAl] using bios,
      by simpa only [properListRequests,readAl] using post,heap⟩
  next =>
    intro address head tailAddress marker registers middle outRegisters headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) tailReserve
    have tailBudget := Nat.le_max_right (headReserve+4) tailReserve
    obtain ⟨head⟩ :=
      print_head_execution_counted $environment (world := world) resources fetched entry source readAl sameDx minimum
        headBudget printedIH false
    have dispatch := print_tail_resources_execution resources head.post head.heap head.tailBound minimum headBudget false
    have tailFrame := dispatch.2.2.2.1
    have tailResources := print_resources_weaken dispatch.2.2.1 tailBudget
    have tailDx := (tailFrame.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx head.post.pair)
    obtain ⟨tailCount,out,after,tailCertificate⟩ := remainderIH
      (printListTailState false head.out (.cell tailAddress)) head.after tailResources dispatch.2.2.2.2.1
      dispatch.2.2.2.2.2.2 head.tailBound tailFrame.character tailDx
    have completed := print_list_cons_completion resources head.bios head.post head.heap head.tailBound minimum
      headBudget tailBudget false tailCertificate.2.1 tailCertificate.2.2.1
    refine ⟨(((3+(1+head.firmware.count))+head.childCount)+4)+tailCount,out,after,?_⟩
    exact ⟨completed.1,by simpa only [consListRequests,readAl] using completed.2.1,
      by simpa only [consListRequests,readAl] using completed.2.2.1,completed.2.2.2⟩
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonNil printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) (tailReserve+2)
    obtain ⟨name,lookup,nonzero,budgetEight,resultEq,requestsEq⟩ := print_atom_budget_shape remainder
    obtain ⟨head⟩ :=
      print_head_execution_counted $environment (world := world) resources fetched entry source readAl sameDx minimum
        headBudget printedIH false
    obtain ⟨characterFirmware,characterOut,characterAfter,nameCount,nameOut,nameAfter,
        closeFirmware,out,after,nameCertificate,cpu,bios,post,heap⟩ :=
      print_list_dotted_completion_counted $environment resources head.bios head.post head.heap lookup nonNil
        minimum headBudget false false false false false
    refine ⟨(((3+(1+head.firmware.count))+head.childCount)+5)+
      ((2+(1+characterFirmware.count)+(2+nameCount))+
      (closeFirmware.firmwareCount+9)),out,after,?_⟩
    exact ⟨cpu,
      by simpa only [dottedListRequests,dottedTailRequests,readAl,requestsEq,List.append_assoc] using bios,
      by simpa only [dottedTailRegisters,dottedListRequests,dottedTailRequests,readAl,resultEq,requestsEq,
        List.append_assoc] using post,heap⟩
))

/-- The mutual semantic derivation now yields a run-indexed count certificate
for every list constructor.  NIL and dotted cases keep the counts selected by
their actual firmware witnesses; cons adds the proved four-step dispatch to
the recursively selected tail count. -/
theorem print_list_machine_counted_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    PrintListMachineCountedGoal context semantic names address marker registers outRegisters requests reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      PrintObjectMachineCountedGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ =>
      PrintListMachineCountedGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_counted_forward_branches environment

/-- The full mutual object derivation now exposes an exact per-run count.
The atom branch is built from its dependent name certificate; the cell branch
adds the actual three-step entry to the recursively selected list count. -/
theorem print_object_machine_counted_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    PrintObjectMachineCountedGoal context semantic names pointer registers outRegisters requests reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ =>
      PrintObjectMachineCountedGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ =>
      PrintListMachineCountedGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_counted_forward_branches environment

/-- Every finite object meaning has a semantic reserve and a per-run exact
machine count; this is the entry point for a later structural numeric bound. -/
theorem print_finite_object_machine_counted_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintObject context semantic names pointer registers outRegisters requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers outRegisters requests reserve ∧
      PrintObjectMachineCountedGoal context semantic names pointer registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_object_has_budget meaning
  exact ⟨reserve,annotation,print_object_machine_counted_forward environment annotation⟩

macro "print_machine_forward_branches" environment:term : tactic => `(tactic| (
  next =>
    intro offset name registers lookup nonzero before world resources entry source bounded initial
    have named := resources.symbols offset name lookup
    have lower : 520≤(before.regs .sp).toNat := by
      have original := resources.lower
      omega
    obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_atom_return_execution $environment (world := world)
      resources.heap resources.code entry resources.cs resources.ss resources.direction lower resources.upper
      resources.context named.1 source named.2 false false false
    refine ⟨count,out,after,bios,?_,heap⟩
    simpa only [initial] using post
  next =>
    intro address registers outRegisters requests reserve list listIH before world resources entry source bounded initial
    have prefixRun := print_cell_entry_resources resources entry bounded source false world
    have entryPost := prefixRun.2.2.1
    have dx := prefixRun.2.2.2.2.2.trans (congrArg PrintRegisters.dx initial)
    obtain ⟨count,out,after,bios,post,heap⟩ := listIH (printCellListEntry false before) world
      prefixRun.2.2.2.1 entryPost.entry prefixRun.2.2.2.2.1 bounded entryPost.marker dx
    have run : BiosExecution (3+count) before out world after (requests.map BiosEvent.teletype) := by
      simpa only [List.nil_append] using bios_execution_append prefixRun.2.1 bios
    exact ⟨3+count,out,after,run,print_cell_list_return entryPost post,heap⟩
  next =>
    intro address head marker registers middle headRequests headReserve fetched printed printedIH
      before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    obtain ⟨headCount,headState,headWorld,headRun,headPost,headHeap,tailBound⟩ :=
      print_head_execution $environment (world := world) resources fetched entry source readAl sameDx minimum
        (by omega) printedIH false
    obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_list_nil_completion $environment resources headRun
      headPost headHeap minimum (by omega) false false
    refine ⟨count,out,after,?_,?_,heap⟩
    · simpa only [properListRequests,readAl] using bios
    · simpa only [properListRequests,readAl] using post
  next =>
    intro address head tailAddress marker registers middle outRegisters headRequests tailRequests headReserve tailReserve
      fetched printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) tailReserve
    have tailBudget := Nat.le_max_right (headReserve+4) tailReserve
    obtain ⟨headCount,headState,headWorld,headRun,headPost,headHeap,tailBound⟩ :=
      print_head_execution $environment (world := world) resources fetched entry source readAl sameDx minimum
        headBudget printedIH false
    have dispatch := print_tail_resources_execution resources headPost headHeap tailBound minimum headBudget false
    have tailFrame := dispatch.2.2.2.1
    have tailResources := print_resources_weaken dispatch.2.2.1 tailBudget
    have tailDx := (tailFrame.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx headPost.pair)
    obtain ⟨tailCount,out,after,tailRun,tailPost,heap⟩ := remainderIH
      (printListTailState false headState (.cell tailAddress)) headWorld tailResources dispatch.2.2.2.2.1
      dispatch.2.2.2.2.2.2 tailBound tailFrame.character tailDx
    have completed := print_list_cons_completion resources headRun headPost headHeap tailBound minimum
      headBudget tailBudget false tailRun tailPost
    refine ⟨(headCount+4)+tailCount,out,after,?_,?_,heap⟩
    · simpa only [consListRequests,readAl] using completed.2.1
    · simpa only [consListRequests,readAl] using completed.2.2.1
  next =>
    intro address head tailOffset marker registers middle tailOut headRequests tailRequests headReserve tailReserve
      fetched nonNil printed remainder printedIH remainderIH before world resources entry source bounded readAl sameDx
    have minimum := print_object_budget_lower printed
    have headBudget := Nat.le_max_left (headReserve+4) (tailReserve+2)
    obtain ⟨name,lookup,nonzero,budgetEight,resultEq,requestsEq⟩ := print_atom_budget_shape remainder
    obtain ⟨headCount,headState,headWorld,headRun,headPost,headHeap,tailBound⟩ :=
      print_head_execution $environment (world := world) resources fetched entry source readAl sameDx minimum
        headBudget printedIH false
    obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_list_dotted_completion $environment resources headRun headPost
      headHeap lookup nonNil minimum headBudget false false false false false
    refine ⟨count,out,after,?_,?_,heap⟩
    · simpa only [dottedListRequests,dottedTailRequests,readAl,requestsEq,List.append_assoc] using bios
    · simpa only [dottedTailRegisters,dottedListRequests,dottedTailRequests,readAl,resultEq,requestsEq,List.append_assoc] using post
))

/-- Full finite object170 forward realization. Both mutually recursive IHs
are discharged by the semantic annotation recursor. Only independent finite
firmware and concrete code/heap/name/stack resources remain as assumptions. -/
theorem print_object_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve) :
    PrintObjectMachineGoal context semantic names pointer registers outRegisters requests reserve := by
  refine PrintObjectBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObjectMachineGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => PrintListMachineGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_forward_branches environment

/-- Full finite list124 forward realization at its actual marker and initial
DX. Head and cons-tail machine runs are proved by mutual semantic induction,
with exact raw output, BIOS request order, caller/SP and heap frames. -/
theorem print_list_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintListBudget context semantic names address marker registers outRegisters requests reserve) :
    PrintListMachineGoal context semantic names address marker registers outRegisters requests reserve := by
  refine PrintListBudget.rec
    (motive_1 := fun pointer registers out requests reserve _ => PrintObjectMachineGoal context semantic names pointer registers out requests reserve)
    (motive_2 := fun address marker registers out requests reserve _ => PrintListMachineGoal context semantic names address marker registers out requests reserve)
    ?_ ?_ ?_ ?_ ?_ meaning
  print_machine_forward_branches environment

/-- Every existing finite object semantics derivation admits a stack reserve
and the full actual realization theorem. This statement does not substitute
an annotated fixture or assume interpreter completion. -/
theorem print_finite_object_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintObject context semantic names pointer registers outRegisters requests) :
    ∃ reserve, PrintObjectBudget context semantic names pointer registers outRegisters requests reserve ∧
      PrintObjectMachineGoal context semantic names pointer registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_object_has_budget meaning
  exact ⟨reserve,annotation,print_object_machine_forward environment annotation⟩

theorem print_finite_list_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {address : Nat} {marker : Byte} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintList context semantic names address marker registers outRegisters requests) :
    ∃ reserve, PrintListBudget context semantic names address marker registers outRegisters requests reserve ∧
      PrintListMachineGoal context semantic names address marker registers outRegisters requests reserve := by
  obtain ⟨reserve,annotation⟩ := print_list_has_budget meaning
  exact ⟨reserve,annotation,print_list_machine_forward environment annotation⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_object_machine_forward
#print axioms SectorLisp.X86.print_list_machine_forward
#print axioms SectorLisp.X86.print_finite_object_machine_forward
#print axioms SectorLisp.X86.print_finite_list_machine_forward
#print axioms SectorLisp.X86.print_object_atom_machine_counted
#print axioms SectorLisp.X86.PrintObjectMachineCountedGoal.erase
#print axioms SectorLisp.X86.PrintListMachineCountedGoal.erase
#print axioms SectorLisp.X86.print_list_machine_counted_forward
#print axioms SectorLisp.X86.print_object_machine_counted_forward
#print axioms SectorLisp.X86.print_finite_object_machine_counted_forward
