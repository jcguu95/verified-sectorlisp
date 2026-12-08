import SectorLisp.X86.GcCollectionBudget
import SectorLisp.X86.GcCopyStackBudget
import SectorLisp.X86.GcCollectionStackPieces

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

private theorem word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word) = BitVec.ofNat 16 4 := by decide
private theorem word_six : (6 : Word) = BitVec.ofNat 16 6 := by decide

/-- Complete actual448 collection: derive recursive copier execution from the
represented finite value, and preserve all original logical/machine/byte-frame
posts with the exact budget. Every instruction input has SP at most entry+4;
the final RET alone crosses this ceiling to entry+6. No additional stack-path,
successful-copy, desired machine-result or matching observed-count premise. -/
theorem gc_collection_lisp_stack_budget {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512 + 4 * (v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 5 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      copy src mark (v.depth+1) src base p = some r ∧
      Steps steps st out ∧
      C.HeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      MachineHeap out (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      out.regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
      PtrInHeap (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) (mapPtr (C.renumber mark base) r.root) v ∧
      OldAgree src (C.compactHeap r.heap mark base (r.next-base)) mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      steps = 16+23*(r.next-base) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) steps st out := by
  have initial := initial_stagedHeap heap order
  obtain ⟨callSteps,callHeap,callCode,callIp⟩ := gc_call_stack_prefix initial loaded entry cs ss
    (by omega) (by omega)
  let called := gcCall4 st
  have callSp : called.regs .sp = st.regs .sp := gc_call_regs st .sp
  have env : GcEnvironment called mark base := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [gc_call_segments]; exact cs
    · rw [gc_call_segments]; exact ss
    · exact (gc_call_regs st .bx).trans bx
    · exact (gc_call_regs st .si).trans heap.frontier
    · exact (gc_call_regs st .dx).trans savedMark
  have calledRoot : called.regs .di = encodePtr p := (gc_call_regs st .di).trans root
  have calledHeap := stagedHeap_initial_machineHeap callHeap
  have calledStage := initial_stagedHeap calledHeap order
  obtain ⟨r,copied,lower,upper,fresh⟩ := copy_complete value
    (stagedHeap_freshFrom calledStage) order (show v.depth < v.depth+1 from by omega)
  obtain ⟨body,bodySteps,post,bodyCost,bodyPrefix⟩ := gc_machine_copy_stack_budget calledHeap.children
    (heapOrdered_oldClosed ordered mark) copied (fun _ _ => rfl)
    calledStage callCode callIp env calledRoot bound (by rw [callSp]; exact stack)
    (by rw [callSp]; omega) (by omega)
  let count := r.next-base
  have nextEq : r.next = base+count := by dsimp [count]; omega
  have moveHeap : StagedHeap body r.heap mark base (base+count) := by
    rw [← nextEq]; exact post.heap
  have moveEnv := env.afterPost post
  have moveSp : body.regs .sp = st.regs .sp+BitVec.ofNat 16 2 := by
    rw [post.sp,callSp,word_two]
  have moveIp : body.ip = 455 := post.returned.trans (gc_call_return_word entry)
  have moveEs : body.segments .es = 0x7c0 := by
    rw [post.segments,gc_call_segments]; exact es
  have moveForward : body.flags.direction = false :=
    post.direction.trans ((gc_call_direction st).trans forward)
  have plusTwo : (st.regs .sp+BitVec.ofNat 16 2).toNat = (st.regs .sp).toNat+2 := by
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have plusFour : (st.regs .sp+BitVec.ofNat 16 4).toNat = (st.regs .sp).toNat+4 := by
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have moveStack : (body.regs .sp).toNat+3 < 32768 := by rw [moveSp,plusTwo]; omega
  obtain ⟨logical,tailSteps,represented,result,tree⟩ := gc_move_lisp_boundary copied nextEq value ordered
    moveHeap post.code moveIp moveEnv.cs moveEs moveEnv.ss moveForward moveEnv.si moveEnv.dx moveStack post.root
  have copiedOrdered := (copy_heap_ordered copied ordered order).1
  obtain ⟨tailTrace,tailHeap,tailReturn,tailEnvironment,tailSp,tailAx⟩ := gc_move_tail_stack_prefix moveHeap
    (heapOrdered_oldClosed copiedOrdered mark) post.code moveIp moveEnv.cs moveEs moveEnv.ss
    moveForward moveEnv.si moveEnv.dx moveStack
  have environmentWord : loadWord body .ss (body.regs .sp) =
      loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) := by
    rw [moveSp]
    exact (gc_post_caller_word post env.ss (offset := st.regs .sp+BitVec.ofNat 16 2)
      (by rw [callSp,plusTwo]; omega) (by rw [plusTwo]; omega)).trans
      (gc_call_caller_word entry ss (by omega) (offset := st.regs .sp+BitVec.ofNat 16 2)
        (by rw [plusTwo]; omega) (by rw [plusTwo]; omega))
  have returnOffset : body.regs .sp+2 = st.regs .sp+BitVec.ofNat 16 4 := by
    rw [moveSp,word_two]
    apply BitVec.eq_of_toNat_eq
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have callerWord : loadWord body .ss (body.regs .sp+2) =
      loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) := by
    rw [returnOffset]
    exact (gc_post_caller_word post env.ss (offset := st.regs .sp+BitVec.ofNat 16 4)
      (by rw [callSp,plusFour]; omega) (by rw [plusFour]; omega)).trans
      (gc_call_caller_word entry ss (by omega) (offset := st.regs .sp+BitVec.ofNat 16 4)
        (by rw [plusFour]; omega) (by rw [plusFour]; omega))
  have agree : OldAgree src (C.compactHeap r.heap mark base count) mark := by
    intro a old
    rw [C.compactHeap_old r.heap mark base count a old]
    exact copy_source_prefix_frame copied (C.regionClosed_initial (heapOrdered_oldClosed ordered mark))
      order (Nat.le_refl _) a (by omega)
  have callCovered := callSteps.weaken
    (show (st.regs .sp).toNat+2≤(st.regs .sp).toNat+4 from by omega)
  have bodyCovered := bodyPrefix.weaken
    (show (called.regs .sp).toNat≤(st.regs .sp).toNat+4 from by rw [callSp]; omega)
  have tailCovered := tailTrace.weaken
    (show (body.regs .sp).toNat+2≤(st.regs .sp).toNat+4 from by rw [moveSp,plusTwo]; omega)
  have wholePrefix := (callCovered.append bodyCovered).append tailCovered
  let out := gcMove4 (gcMovePrep4 body)
  refine ⟨r,out,(4+bodySteps)+8,copied,wholePrefix.trace,
    logical,represented,result,mapped_ptr_bound post.heap.order post.heap.lower post.rootBound post.rootAllowed,
    tree,agree,tailReturn.trans callerWord,
    tailEnvironment.trans environmentWord,?_,?_,?_,?_,?_,?_,wholePrefix⟩
  · rw [tailSp,moveSp,word_four,word_six]
    apply BitVec.eq_of_toNat_eq
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro address outside
    have bodyOutside : GcOutside called base r.next (v.depth+1) address := by
      unfold CollectionOutside at outside
      unfold GcOutside
      rw [callSp]
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl low
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inr (Or.inr high)
    have heapOutside : address.toNat < 64512+4*mark ∨ 64512+4*(mark+count) ≤ address.toNat := by
      unfold CollectionOutside at outside
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl (by omega)
      · exact Or.inl below
      · exact Or.inr (by omega)
    have callOutside : address.toNat < 31744+(st.regs .sp).toNat ∨
        31744+(st.regs .sp).toNat+2 ≤ address.toNat := by
      unfold CollectionOutside at outside
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl (by omega)
      · exact Or.inr above
      · exact Or.inr (by omega)
    exact (gc_move_heap_byte_frame moveHeap moveEs moveForward moveEnv.si moveEnv.dx heapOutside).trans
      ((post.outsideBytes address bodyOutside).trans (gc_call_byte_frame entry ss (by omega) callOutside))
  · exact (gc_move_segments body).trans (post.segments.trans (gc_call_segments st))
  · exact (gc_move_direction body).trans (post.direction.trans (gc_call_direction st))
  · intro reg ax cx dx di si sp
    have afterBody := post.registers reg ax di sp cx
    have afterCall : called.regs reg = st.regs reg := by
      change (gcCall4 st).regs reg = st.regs reg
      cases reg <;> simp only [gc_call_regs] <;> contradiction
    exact (gc_move_register_frame body reg cx dx di si sp).trans (afterBody.trans afterCall)

  · rw [bodyCost]
    omega

/-- Initial validity yields final validity and the complete actual stack prefix. -/
theorem gc_collection_valid_lisp_stack_budget {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (valid : HeapInvariant src base)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512 + 4 * (v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 5 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      Steps steps st out ∧
      MachineHeap out (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      HeapInvariant (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      PtrInHeap (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      out.regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) (mapPtr (C.renumber mark base) r.root) v ∧
      C.HeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      OldAgree src (C.compactHeap r.heap mark base (r.next-base)) mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      steps = 16+23*(r.next-base) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) steps st out := by
  obtain ⟨r,out,steps,copied,trace,logical,represented,result,resultBound,tree,agree,
    returned,environment,stackResult,outsideFrame,segments,direction,registers,cost,stackPrefix⟩ := gc_collection_lisp_stack_budget heap valid.ordered value order
      loaded entry cs ss es bx forward root bound savedMark stack stackUpper capacity
  exact ⟨r,out,steps,trace,represented,copy_compact_heap_invariant copied valid order,
    resultBound,result,tree,logical,agree,returned,environment,stackResult,outsideFrame,segments,direction,registers,cost,stackPrefix⟩

/-- Every actual observed first-SP-return path, at any observed count, has the
same complete valid Lisp collection result, caller state, world and empty events.
This concerns the GC boundary, not full evaluator or whole binary certification. -/
theorem gc_collection_valid_lisp_first_sp_return {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (valid : HeapInvariant src base)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512 + 4 * (v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 5 < 32768)
    (capacity : base + v.cells < 8192) (world : BiosWorld) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      Steps steps st out ∧
      MachineHeap out (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      HeapInvariant (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      PtrInHeap (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      out.regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) (mapPtr (C.renumber mark base) r.root) v ∧
      C.HeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      OldAgree src (C.compactHeap r.heap mark base (r.next-base)) mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      steps = 16+23*(r.next-base) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) steps st out ∧
      BiosExecutionUntil (fun current => (st.regs .sp).toNat+4<(current.regs .sp).toNat)
        steps st out world world [] ∧
      (∀ observedCount actual after events,
        BiosExecutionUntil (fun current => (st.regs .sp).toNat+4<(current.regs .sp).toNat)
          observedCount st actual world after events →
        observedCount=steps ∧ actual=out ∧ after=world ∧ events=[]) := by
  obtain ⟨r,out,steps,trace,represented,validOut,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,outsideFrame,segments,direction,registers,cost,stackPrefix⟩ :=
    gc_collection_valid_lisp_stack_budget heap valid value order loaded entry cs ss es bx forward
      root bound savedMark stack stackUpper capacity
  have outSp : (out.regs .sp).toNat=(st.regs .sp).toNat+6 := by
    rw [stackResult]
    have six : (6 : Word).toNat=6 := by decide
    simp only [BitVec.toNat_add,six]
    omega
  have crossed : (st.regs .sp).toNat+4<(out.regs .sp).toNat := by rw [outSp]; omega
  obtain ⟨reference,allObserved⟩ := stackPrefix.firstSpReturn crossed world
  exact ⟨r,out,steps,trace,represented,validOut,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,outsideFrame,segments,direction,registers,cost,stackPrefix,
    reference,allObserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_collection_lisp_stack_budget
#print axioms SectorLisp.X86.gc_collection_valid_lisp_stack_budget
#print axioms SectorLisp.X86.gc_collection_valid_lisp_first_sp_return
