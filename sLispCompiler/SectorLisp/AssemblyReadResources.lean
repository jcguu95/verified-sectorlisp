import SectorLisp.AssemblyReadStack
import SectorLisp.AssemblyReadNames
import SectorLisp.AssemblyReadScratchBudget

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Explicit semantic memory/stack budget for the subsequent machine theorem.
There is no CPU execution, termination, BIOS call or desired machine output in
this predicate. Firmware ABI and initial machine representation remain separate
obligations. Local stack allowances still require machine-routine discharge. -/
structure ReaderResources (initial finalState : ReaderState) (sp budget : Nat) : Prop where
  stackRoom : 512+budget≤sp
  stackUpper : sp+1<32768
  heap : finalState.eval.data.next<8192
  table : finalState.finish<sp-budget
  fields : ∀ symbol car cdr, initial.eval.atomicFields symbol=some (car,cdr) → symbol+3<sp-budget
  scratch : ReaderScratchBudget initial finalState

/-- A completed semantic scan leaves heap/table/atomic data unchanged and
consumes a bounded queue prefix. Its continuation inherits the same resources
with any smaller stack allowance, without a post-scan machine-state premise. -/
theorem reader_resources_scan {context : ReaderContext} {initial finalState : ReaderState}
    {result : X86.TokenScanResult} {sp budget continuationBudget : Nat}
    (observed : X86.scanToken initial.pending [] initial.eval.world.keys=some result)
    (resources : ReaderResources initial finalState sp budget) (smaller : continuationBudget≤budget) :
    ReaderResources (scanState context initial result) finalState sp continuationBudget := by
  have queue := reader_queue_length (reader_queue_frame_scan (context := context) observed)
  have scratch : ReaderScratchBudget (scanState context initial result) finalState := by
    have bound := resources.scratch
    unfold ReaderScratchBudget at bound ⊢
    omega
  refine ⟨by have room := resources.stackRoom; omega,resources.stackUpper,resources.heap,
    by have bound := resources.table; omega,?_,scratch⟩
  intro symbol car cdr defined
  have bound := resources.fields symbol car cdr defined
  omega

/-- The nonempty constructor's whole resource budget implies both recursive
children's budgets. The head CALL saves two bytes; the tail PUSH/CALL saves
four. Names can grow during the head, but their computed final table bound
controls the child floors. Heap and queue bounds are derived from semantics. -/
theorem reader_resources_list_children {context : ReaderContext}
    {input headState tailState : ReaderState} {token : List X86.Byte} {head tail : Ptr}
    {headEvents tailEvents : List X86.BiosEvent} {headBudget tailBudget sp : Nat}
    (headCertificate : ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : ListStack context headState tailState tail tailEvents tailBudget)
    (resources : ReaderResources input (allocState tailState head tail) sp (listStackBudget headBudget tailBudget)) :
    ReaderResources input headState (sp-2) headBudget ∧
      ReaderResources headState tailState (sp-4) tailBudget := by
  have headSemantic := object_stack_semantics headCertificate
  have tailSemantic := list_stack_semantics tailCertificate
  have headHeap := read_object_heap_frame headSemantic
  have tailHeap := read_list_heap_frame tailSemantic
  have allocatedHeap := reader_heap_frame_alloc tailState head tail
  have headToFinal := Nat.le_trans tailHeap.1 allocatedHeap.1
  have names := read_list_name_frame tailSemantic
  have headToFinalNames : headState.finish≤(allocState tailState head tail).finish := names.1
  have headQueue := reader_queue_length (read_object_queue_frame headSemantic)
  have bounds := list_stack_budget_bounds headBudget tailBudget
  have room := resources.stackRoom
  have upper := resources.stackUpper
  have table := resources.table
  have heap := resources.heap
  have headScratch : ReaderScratchBudget input headState := by
    have bound := resources.scratch
    unfold ReaderScratchBudget at bound ⊢
    omega
  have tailScratch : ReaderScratchBudget headState tailState := by
    have bound := resources.scratch
    have tailToFinal := allocatedHeap.1
    unfold ReaderScratchBudget at bound ⊢
    omega
  have headResources : ReaderResources input headState (sp-2) headBudget := by
    refine ⟨by omega,by omega,by omega,by omega,?_,headScratch⟩
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  have tailResources : ReaderResources headState tailState (sp-4) tailBudget := by
    refine ⟨by omega,by omega,by change tailState.eval.data.next+1<8192 at heap; omega,
      by change tailState.finish<sp-listStackBudget headBudget tailBudget at table; omega,?_,tailScratch⟩
    intro symbol car cdr defined
    rw [headHeap.2.2] at defined
    have bound := resources.fields symbol car cdr defined
    omega
  exact ⟨headResources,tailResources⟩

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_resources_scan
#print axioms SectorLisp.AssemblyReader.reader_resources_list_children
