import SectorLisp.AssemblyReadResources

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Pure name-region conditions for the mutual machine proof. The original
atomic fields lie before the current symbol frontier, code lies below it,
and the computed final frontier fits in the common spare interval. There is
no CPU execution, RAM-zero assertion or desired machine post in this record. -/
structure ReaderNameSpace (initial finalState : ReaderState) (sp budget limit : Nat) : Prop where
  codeLower : 471≤initial.finish
  fieldsBefore : ∀ symbol car cdr, initial.eval.atomicFields symbol=some (car,cdr) → symbol+3<initial.finish
  within : finalState.finish≤limit
  limitFloor : limit<sp-budget

/-- Full semantic arithmetic budget. Actual initial ReaderSpareBytes and
machine/firmware representation remain separate refinement hypotheses. -/
structure ReaderWholeResources (initial finalState : ReaderState) (sp budget limit : Nat) : Prop where
  resources : ReaderResources initial finalState sp budget
  names : ReaderNameSpace initial finalState sp budget limit

/-- Scanner updates do not change the table/frontier or partial atomic view.
A smaller continuation allowance retains the same spare-region arithmetic. -/
theorem reader_name_space_scan {context : ReaderContext} {initial finalState : ReaderState}
    {result : X86.TokenScanResult} {sp budget continuationBudget limit : Nat}
    (space : ReaderNameSpace initial finalState sp budget limit) (smaller : continuationBudget≤budget) :
    ReaderNameSpace (scanState context initial result) finalState sp continuationBudget limit := by
  exact ⟨space.codeLower,space.fieldsBefore,space.within,by have bound := space.limitFloor; omega⟩

/-- The same observed semantic scan passes the combined heap/queue/stack and
name-region budget into its continuation, without a post-scan state input. -/
theorem reader_whole_resources_scan {context : ReaderContext} {initial finalState : ReaderState}
    {result : X86.TokenScanResult} {sp budget continuationBudget limit : Nat}
    (observed : X86.scanToken initial.pending [] initial.eval.world.keys=some result)
    (whole : ReaderWholeResources initial finalState sp budget limit) (smaller : continuationBudget≤budget) :
    ReaderWholeResources (scanState context initial result) finalState sp continuationBudget limit :=
  ⟨reader_resources_scan (context := context) observed whole.resources smaller,reader_name_space_scan (context := context) whole.names smaller⟩

/-- For one cons constructor the whole budget yields both child budgets with
one common spare limit. Head CALL consumes two stack bytes; saved-head/tail CALL
consumes four. Semantic name growth and preserved partial atomic fields derive
all child name-region conditions, rather than assuming them after recursion. -/
theorem reader_whole_resources_list_children {context : ReaderContext}
    {input headState tailState : ReaderState} {token : List X86.Byte} {head tail : Ptr}
    {headEvents tailEvents : List X86.BiosEvent} {headBudget tailBudget sp limit : Nat}
    (headCertificate : ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : ListStack context headState tailState tail tailEvents tailBudget)
    (whole : ReaderWholeResources input (allocState tailState head tail) sp (listStackBudget headBudget tailBudget) limit) :
    ReaderWholeResources input headState (sp-2) headBudget limit ∧
      ReaderWholeResources headState tailState (sp-4) tailBudget limit := by
  have childResources := reader_resources_list_children headCertificate tailCertificate whole.resources
  have headSemantic := object_stack_semantics headCertificate
  have tailSemantic := list_stack_semantics tailCertificate
  have headNames := read_object_name_frame headSemantic
  have tailNames := read_list_name_frame tailSemantic
  have headHeap := read_object_heap_frame headSemantic
  have bounds := list_stack_budget_bounds headBudget tailBudget
  have limitFloor := whole.names.limitFloor
  have finalWithin : tailState.finish≤limit := whole.names.within
  have room := whole.resources.stackRoom
  have headSpace : ReaderNameSpace input headState (sp-2) headBudget limit :=
    ⟨whole.names.codeLower,whole.names.fieldsBefore,Nat.le_trans tailNames.1 finalWithin,by omega⟩
  have tailSpace : ReaderNameSpace headState tailState (sp-4) tailBudget limit := by
    refine ⟨Nat.le_trans whole.names.codeLower headNames.1,?_,finalWithin,by omega⟩
    intro symbol car cdr defined
    rw [headHeap.2.2] at defined
    have before := whole.names.fieldsBefore symbol car cdr defined
    exact Nat.lt_of_lt_of_le before headNames.1
  exact ⟨⟨childResources.1,headSpace⟩,⟨childResources.2,tailSpace⟩⟩

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_name_space_scan
#print axioms SectorLisp.AssemblyReader.reader_whole_resources_scan
#print axioms SectorLisp.AssemblyReader.reader_whole_resources_list_children
