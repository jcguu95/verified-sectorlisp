import SectorLisp.AssemblyReadQueue
import SectorLisp.AssemblyReadHeap

namespace SectorLisp.AssemblyReader

/-- Conservative whole-read scratch budget: use the final heap frontier and
all original available keys. Every intermediate scan then fits even though
heap allocation and input consumption proceed in different orders. No machine
execution, desired result or successful BIOS call is encoded in this bound. -/
def ReaderScratchBudget (initial finalState : ReaderState) : Prop :=
  32768+4*finalState.eval.data.next+initial.eval.world.keys.length+1<65536

theorem reader_scratch_budget_between {initial stage finalState : ReaderState}
    (heap : stage.eval.data.next≤finalState.eval.data.next)
    (keys : stage.eval.world.keys.length≤initial.eval.world.keys.length)
    (budget : ReaderScratchBudget initial finalState) :
    32768+4*stage.eval.data.next+stage.eval.world.keys.length+1<65536 := by
  unfold ReaderScratchBudget at budget
  omega

/-- The initial scanner bound follows from the whole semantic read's final
heap bound, rather than treating the initial heap size as the peak size. -/
theorem read_scratch_initial {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : Read context st out value events)
    (budget : ReaderScratchBudget st out) :
    32768+4*st.eval.data.next+st.eval.world.keys.length+1<65536 :=
  reader_scratch_budget_between (stage := st) (read_heap_frame run).1 (Nat.le_refl _) budget

/-- For one nonempty constructor, the whole final allocation budget derives
all four intermediate scanner-capacity bounds. Heap monotonicity and exact
queue suffix proofs come from the same semantic head/tail derivations. These
are resource implications; recursive machine correctness is still separate. -/
theorem read_list_cons_scratch_budgets {context : ReaderContext}
    {initial headState tailState : ReaderState} {result : X86.TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List X86.BiosEvent}
    (observed : X86.scanToken initial.pending [] initial.eval.world.keys=some result)
    (headRun : ReadObject context result.token (scanState context initial result) headState head headEvents)
    (tailRun : ReadList context headState tailState tail tailEvents)
    (budget : ReaderScratchBudget initial (allocState tailState head tail)) :
    (32768+4*initial.eval.data.next+initial.eval.world.keys.length+1<65536) ∧
      (32768+4*(scanState context initial result).eval.data.next+
        (scanState context initial result).eval.world.keys.length+1<65536) ∧
      (32768+4*headState.eval.data.next+headState.eval.world.keys.length+1<65536) ∧
      (32768+4*tailState.eval.data.next+tailState.eval.world.keys.length+1<65536) := by
  have scanQueue := reader_queue_frame_scan (context := context) observed
  have headQueue := read_object_queue_frame headRun
  have tailQueue := read_list_queue_frame tailRun
  have initialHeadQueue := reader_queue_frame_trans scanQueue headQueue
  have initialTailQueue := reader_queue_frame_trans initialHeadQueue tailQueue
  have headHeap := read_object_heap_frame headRun
  have tailHeap := read_list_heap_frame tailRun
  have allocatedHeap := reader_heap_frame_alloc tailState head tail
  have initialHeap : initial.eval.data.next≤(allocState tailState head tail).eval.data.next :=
    Nat.le_trans (Nat.le_trans headHeap.1 tailHeap.1) allocatedHeap.1
  exact ⟨reader_scratch_budget_between (stage := initial) initialHeap (Nat.le_refl _) budget,
    reader_scratch_budget_between (stage := scanState context initial result) initialHeap (reader_queue_length scanQueue) budget,
    reader_scratch_budget_between (stage := headState) (Nat.le_trans tailHeap.1 allocatedHeap.1) (reader_queue_length initialHeadQueue) budget,
    reader_scratch_budget_between (stage := tailState) allocatedHeap.1 (reader_queue_length initialTailQueue) budget⟩

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_scratch_budget_between
#print axioms SectorLisp.AssemblyReader.read_scratch_initial
#print axioms SectorLisp.AssemblyReader.read_list_cons_scratch_budgets
