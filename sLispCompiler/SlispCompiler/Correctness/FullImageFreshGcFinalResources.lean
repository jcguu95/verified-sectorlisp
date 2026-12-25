import SlispCompiler.Correctness.FullImageFreshGcFinalBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 3000000

/-- The actual fresh parent trace carries the final logical heap and all byte
views needed by an owned recursive post.  The strict predecessor-fuel IH and
static-frontier resource remain explicit; this is not the completed induction. -/
theorem fullImageGc_fresh_body_final_resources_from_run
    {text : String} {image : Image} {src h : Heap}
    {mark base fuel next a : Nat} {car cdr : Ptr} {r : CopyResult}
    {st : State} {returnIp : Nat}
    (compiled : Full.compile text = .ok image)
    (sourceChildren : ∀ cell p q, src cell = some (p,q) →
      PtrInHeap base p ∧ PtrInHeap base q)
    (closed : OldClosed src mark)
    (notOld : ¬ a < mark)
    (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h next (.cell a) = some r)
    (agree : OldAgree src h base)
    (entry : FullImageGcRecursiveEntry image st h mark base next (.cell a)
      returnIp)
    (dataBytes : DataBytesLoaded image st)
    (bx : st.regs .bx = 2)
    (si : st.regs .si = encodeCell base)
    (direction : st.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) st)
    (staticBound : image.initialHeap.size ≤ base)
    (parentFinishRoom : r.next + 1 < 8192)
    (ih : FullImageGcMachineRefinesWithFinishAt image fuel) :
    ∃ rp rq child afterCar carSteps afterCdr cdrSteps target,
      ArchitectureCore.Steps
        (11+carSteps+3+cdrSteps+19) st
        (gcAdjust3 (cons6
          (fullImageGcFinishConsAfterHeapSkip afterCdr target))) ∧
      copy src mark fuel h next car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      r = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      FullImageGcRecursiveOwnedPost image child afterCar rp.heap mark base next
        rp.next carSteps rp.root ∧
      FullImageGcCdrRawTransport image afterCar (gcCdr3 afterCar) src rp.heap
        mark base rp.next rp.root cdr ∧
      FullImageGcRecursiveOwnedPost image (gcCdr3 afterCar) afterCdr rq.heap
        mark base rp.next rq.next cdrSteps rq.root ∧
      lookupLabel image.labels 6 = .ok target ∧
      let before := cons6
        (fullImageGcFinishConsAfterHeapSkip afterCdr target)
      ArchitectureCore.Steps 19 afterCdr (gcAdjust3 before) ∧
      FullImageGcAdjustedResult (gcCdr3 afterCar) before
        (gcAdjust3 before) mark base rq.next ∧
      StagedHeap (gcAdjust3 before) r.heap mark base r.next ∧
      RuntimePatchesLoaded image (gcAdjust3 before) ∧
      CodeBytesLoaded image (gcAdjust3 before) ∧
      DataBytesLoaded image (gcAdjust3 before) ∧
      FullImageGcFreshPrefixFrame st child := by
  obtain ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,trace,carRun,cdrRun,
      result,carOwned,transport,cdrOwned,found,finishSteps,adjusted,prefixFrame⟩ :=
    fullImageGc_fresh_body_adjusted_from_run compiled sourceChildren closed
      notOld source copyRun agree entry dataBytes bx si direction stackBudget
      parentFinishRoom staticBound ih
  have staged := cdrOwned.finishAdjusted_staged transport cdrRun (target := target)
  have finalStage : StagedHeap
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)))
      r.heap mark base r.next := by
    rw [result]
    exact staged
  have sourceFloor : image.initialHeap.size ≤ rq.next := by
    have := cdrOwned.post.staged.lower
    omega
  have views := cdrOwned.finishAdjusted_byteViews compiled transport sourceFloor
    (target := target)
  exact ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,trace,carRun,cdrRun,
    result,carOwned,transport,cdrOwned,found,finishSteps,adjusted,finalStage,
    views.1,views.2.1,views.2.2,prefixFrame⟩

#print axioms SlispCompiler.Correctness.fullImageGc_fresh_body_final_resources_from_run
end SlispCompiler.Correctness
