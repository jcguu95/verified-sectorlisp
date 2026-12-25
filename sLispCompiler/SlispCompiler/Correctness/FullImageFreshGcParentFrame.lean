import SlispCompiler.Correctness.FullImageFreshGcFinalFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The original-parent state fields needed by the full recursive post.
Caller IP and outside-memory bytes are separate obligations. -/
structure FullImageGcParentFrame (before out : State) : Prop where
  sp : out.regs .sp = before.regs .sp+2
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → reg ≠ .cx →
    out.regs reg = before.regs reg
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction

private theorem cdrPrefix_protected (st : State) (reg : Reg)
    (notDi : reg ≠ .di) (notSp : reg ≠ .sp) :
    (gcCdr3 st).regs reg = st.regs reg := by
  rw [gc_cdr_regs]
  cases reg <;> first
    | exact False.elim (notDi rfl)
    | exact False.elim (notSp rfl)
    | rfl

/-- Actual car/cdr calls and the finish restore original-parent SP and its
protected frame; neither a successful outer return nor a memory oracle is an
input to this theorem. -/
theorem FullImageGcRecursivePost.freshParent_frame
    {image : Image} {st child afterCar afterCdr : State} {carHeap cdrHeap : Heap}
    {mark base next carNext cdrNext carCount cdrCount target : Nat} {carRoot cdrRoot : Ptr}
    (prefixFrame : FullImageGcFreshPrefixFrame st child)
    (carPost : FullImageGcRecursivePost image child afterCar carHeap mark base
      next carNext carCount carRoot)
    (cdrPost : FullImageGcRecursivePost image (gcCdr3 afterCar) afterCdr cdrHeap mark
      base carNext cdrNext cdrCount cdrRoot) :
    FullImageGcParentFrame st
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))) := by
  have cdrSp : (gcCdr3 afterCar).regs .sp = child.regs .sp := by
    rw [gc_cdr_regs,carPost.sp]
    change child.regs .sp+BitVec.ofNat 16 2-BitVec.ofNat 16 2 = child.regs .sp
    exact BitVec.add_sub_cancel _ _
  have finalFrame := cdrPost.finishAdjusted_protected (target := target)
  refine ⟨?_,?_,?_,?_⟩
  · rw [fullImageGcFinishAdjusted_registers,cdrPost.sp,cdrSp,prefixFrame.sp]
    change (st.regs .sp-BitVec.ofNat 16 4+BitVec.ofNat 16 2)+BitVec.ofNat 16 4 =
      st.regs .sp+BitVec.ofNat 16 2
    rw [BitVec.add_assoc,
      show BitVec.ofNat 16 2+BitVec.ofNat 16 4 = BitVec.ofNat 16 4+BitVec.ofNat 16 2 by decide,
      ← BitVec.add_assoc,BitVec.sub_add_cancel]
  · intro reg notAx notDi notSp notCx
    exact (finalFrame.1 reg notAx notDi notSp notCx).trans
      ((cdrPrefix_protected afterCar reg notDi notSp).trans
        ((carPost.registers reg notAx notDi notSp notCx).trans
          (prefixFrame.registers reg notDi notSp)))
  · exact finalFrame.2.1.trans ((gc_cdr_segments afterCar).trans
      (carPost.segments.trans prefixFrame.segments))
  · exact finalFrame.2.2.trans ((gc_cdr_direction afterCar).trans
      (carPost.direction.trans prefixFrame.direction))

theorem fullImageGc_fresh_body_parent_resources_from_run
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
      FullImageGcFreshPrefixFrame st child ∧
      FullImageGcParentFrame st (gcAdjust3 before) := by
  obtain ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,trace,carRun,cdrRun,
      result,carOwned,transport,cdrOwned,found,finishSteps,adjusted,staged,runtime,
      code,data,prefixFrame⟩ :=
    fullImageGc_fresh_body_final_resources_from_run compiled sourceChildren closed
      notOld source copyRun agree entry dataBytes bx si direction stackBudget
      staticBound parentFinishRoom ih
  have parentFrame := FullImageGcRecursivePost.freshParent_frame prefixFrame carOwned.post cdrOwned.post
    (target := target)
  exact ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,trace,carRun,cdrRun,
    result,carOwned,transport,cdrOwned,found,finishSteps,adjusted,staged,runtime,
    code,data,prefixFrame,parentFrame⟩

#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.freshParent_frame
#print axioms SlispCompiler.Correctness.fullImageGc_fresh_body_parent_resources_from_run
end SlispCompiler.Correctness
