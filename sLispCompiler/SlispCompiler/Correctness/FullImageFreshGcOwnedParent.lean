import SlispCompiler.Correctness.FullImageFreshGcParentBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Byte preservation at the original caller word, together with SP restoration,
identifies the word read by the final actual RET. -/
theorem FullImageGcParentFrame.adjusted_returned
    {st before : State} {initialNext finalNext count : Nat}
    (frame : FullImageGcParentFrame st (gcAdjust3 before))
    (ss : st.segments .ss=0x7c0)
    (upper : (st.regs .sp).toNat+1<32768)
    (outside : ∀ p : Address, GcOutside st initialNext finalNext count p →
      (gcAdjust3 before).memory p=st.memory p) :
    (gcAdjust3 before).ip=loadWord st .ss (st.regs .sp) := by
  have eq : before.regs .sp+2=st.regs .sp+2 :=
    (gc_adjust_regs before .sp).symm.trans frame.sp
  have beforeSp : before.regs .sp=st.regs .sp := by
    have cancel := congrArg (fun w : Word => w-2) eq
    simpa only [BitVec.add_sub_cancel] using cancel
  let p := physical (st.segments .ss) (st.regs .sp)
  have point : p.toNat=31744+(st.regs .sp).toNat := by
    change (physical (st.segments .ss) (st.regs .sp)).toNat=_
    rw [ss,physical_boot_toNat]
  have next : (p+1).toNat=p.toNat+1 := address_next_toNat (by omega)
  have word : loadWord (gcAdjust3 before) .ss (st.regs .sp)=
      loadWord st .ss (st.regs .sp) := by
    change read16 (gcAdjust3 before).memory
      (physical ((gcAdjust3 before).segments .ss) (st.regs .sp)) = read16 st.memory p
    rw [frame.segments]
    change read16 (gcAdjust3 before).memory p=read16 st.memory p
    unfold read16
    rw [outside p (Or.inr (Or.inl ⟨by omega,by omega⟩)),
      outside (p+1) (Or.inr (Or.inl ⟨by omega,by omega⟩))]
  rw [gc_adjust_return,beforeSp]
  exact word

/-- The full fresh parent owned post is derived from the actual native trace,
both smaller-fuel calls, and bounded write frames. This closes the fresh case;
the predecessor-fuel implementation remains an input here. -/
theorem fullImageGc_fresh_owned_from_run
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
    (parentFinishRoom : r.next+1<8192)
    (ih : FullImageGcMachineRefinesWithFinishAt image fuel) :
    ∃ out count, FullImageGcRecursiveOwnedPost image st out r.heap
      mark base next r.next count r.root := by
  obtain ⟨rp,rq,child,afterCar,carSteps,afterCdr,cdrSteps,target,trace,carRun,cdrRun,
      result,carOwned,transport,cdrOwned,found,finishSteps,adjusted,staged,runtime,
      code,data,prefixFrame,parentFrame⟩ :=
    fullImageGc_fresh_body_parent_resources_from_run compiled sourceChildren closed
      notOld source copyRun agree entry dataBytes bx si direction stackBudget
      staticBound parentFinishRoom ih
  have floor : 16420 ≤ (st.regs .sp).toNat := by
    unfold FullImageGcRecursiveStackBudget at stackBudget; omega
  have outside := FullImageGcRecursivePost.freshParent_outside prefixFrame
    entry.stackSegment floor entry.stackUpper carOwned.post transport cdrOwned
    (target := target)
  have returned := parentFrame.adjusted_returned entry.stackSegment
    entry.stackUpper outside
  refine ⟨gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target)),
    11+carSteps+3+cdrSteps+19,?_,data,by omega,parentFinishRoom⟩
  refine ⟨trace,?_,staged,runtime,code,?_,parentFrame.sp,returned,
    parentFrame.registers,parentFrame.segments,parentFrame.direction,?_⟩
  · rw [result]
    have := carOwned.post.nextLower
    have := cdrOwned.post.nextLower
    change next ≤ rq.next+1
    omega
  · rw [result]
    exact adjusted.resultWord
  · rw [result]
    exact outside

#print axioms SlispCompiler.Correctness.FullImageGcParentFrame.adjusted_returned
#print axioms SlispCompiler.Correctness.fullImageGc_fresh_owned_from_run
end SlispCompiler.Correctness
