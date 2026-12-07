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
