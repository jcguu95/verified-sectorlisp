import SlispCompiler.Correctness.FullImageFreshGcFinalFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual allocation memory/register/segment frames identify the same two
Cons stores as the source finish state. IP and arithmetic flags do not occur
in the pair RAM formula, so no second successful execution is needed. -/
theorem fullImageGcFinishAllocation_cons_memory {before allocation : State} (target : Nat)
    (memory : allocation.memory = (gcFinish2 before).memory)
    (segments : allocation.segments = before.segments)
    (registers : ∀ r, allocation.regs r = if r = .di then loadWord before .ss (before.regs .sp) else before.regs r) :
    (cons3 allocation).memory = (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip before target))).memory := by
  let canonical := fullImageGcFinishConsAfterHeapSkip before target
  have canonicalSegments : canonical.segments = before.segments := by
    rw [fullImageGcFinishConsFrame_segments]; rfl
  have regs : allocation.regs = canonical.regs := by
    funext r
    rw [fullImageGcFinishConsFrame_registers]
    exact (registers r).trans (gc_finish_entry_regs before r).symm
  have mem : allocation.memory = canonical.memory := memory.trans (fullImageGcFinishConsFrame_memory before target).symm
  have seg : allocation.segments = canonical.segments := segments.trans canonicalSegments.symm
  change (cons3 allocation).memory = (cons3 canonical).memory
  rw [cons3_memory,cons3_memory]
  simp only [consFirst,consSecond,mem,seg,regs]

/-- The actual event finish memory/frontier/segment frames transport the
source updated staged heap, including every old and newly allocated cell. -/
theorem FullImageGcRecursiveOwnedPost.finish_event_memory_staged
    {image : Image} {afterCar child afterCdr final : State} {src heap outHeap : Heap}
    {mark base next outNext count fuel target : Nat} {carRoot cdr cdrRoot : Ptr}
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark base next outNext count cdrRoot)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap mark base next carRoot cdr)
    (run : copy src mark fuel heap next cdr = some ⟨outHeap,outNext,cdrRoot⟩)
    (memory : final.memory = (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).memory)
    (segments : final.segments = afterCdr.segments)
    (frontier : final.regs .cx = encodeCell (outNext+1)) :
    StagedHeap final (write outHeap outNext (carRoot,cdrRoot)) mark base (outNext+1) := by
  have stage := owned.finishAdjusted_staged transport run (target := target)
  have canonicalSegments : (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).segments = afterCdr.segments := by
    exact fullImageGcFinishAdjusted_segments afterCdr target
  have canonicalCx : (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).regs .cx = encodeCell (outNext+1) := by
    rw [fullImageGcFinishAdjusted_registers,owned.post.staged.frontier,encodeCell_succ]
  exact stagedHeap_frame stage (congrFun (segments.trans canonicalSegments.symm) .ds) memory (frontier.trans canonicalCx.symm)

end SlispCompiler.Correctness
