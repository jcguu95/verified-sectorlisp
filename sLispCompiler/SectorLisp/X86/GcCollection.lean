import SectorLisp.X86.GcRecursiveMachine
import SectorLisp.X86.GcCallPrelude
import SectorLisp.X86.GcLispBoundary
import SectorLisp.X86.GcLogicalInvariant

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word) = BitVec.ofNat 16 4 := by decide
private theorem word_six : (6 : Word) = BitVec.ofNat 16 6 := by decide

/-- A conservative complete-write footprint for collection: its bounded
recursive stack plus the consumed saved-mark slot, and heap bytes from mark
through the final scratch frontier. Both sides are retained. -/
def CollectionOutside (st : State) (mark finalNext depth : Nat) (p : Address) : Prop :=
  p.toNat < 31744+((st.regs .sp).toNat-4*depth) ∨
  (31744+(st.regs .sp).toNat+2 ≤ p.toNat ∧ p.toNat < 64512+4*mark) ∨
  64512+4*finalNext ≤ p.toNat

/-- The actual byte-count preparation and REP stores preserve every byte
outside the relocation destination. The footprint comes from real writes. -/
theorem gc_move_heap_byte_frame {st : State} {h : Heap} {mark base count : Nat}
    (heap : StagedHeap st h mark base (base+count))
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (si : st.regs .si = encodeCell base) (dx : st.regs .dx = encodeCell mark)
    {p : Address} (outside : p.toNat < 64512+4*mark ∨ 64512+4*(mark+count) ≤ p.toNat) :
    (gcMove4 (gcMovePrep4 st)).memory p = st.memory p := by
  let prep := gcMovePrep4 st
  have segments : prep.segments = st.segments := gc_move_prep_segments st
  have memory : prep.memory = st.memory := gc_move_prep_memory st
  have prepDs : prep.segments .ds = 0x7c0 := (congrFun segments .ds).trans heap.ds
  have prepEs : prep.segments .es = 0x7c0 := (congrFun segments .es).trans es
  have direction : prep.flags.direction = false := (gc_move_prep_direction st).trans forward
  have prepSi : prep.regs .si = encodeCell base :=
    (gc_move_prep_reg_frame st .si (by decide) (by decide) (by decide)).trans si
  have prepDi : prep.regs .di = encodeCell mark := (gc_move_prep_di_cx st).1.trans dx
  have prepCx : prep.regs .cx = BitVec.ofNat 16 (4*count) := gc_move_prep_count heap si
  have capacity := heap.capacity
  have order := heap.order
  have sourceNat : (prep.regs .si).toNat = 32768+4*base := by
    rw [prepSi,encodeCell_toNat (by omega)]
  have destinationNat : (prep.regs .di).toNat = 32768+4*mark := by
    rw [prepDi,encodeCell_toNat (by omega)]
  have countNat : (prep.regs .cx).toNat = 4*count := by
    rw [prepCx]; simp only [BitVec.toNat_ofNat]; omega
  have sourceBound : (prep.regs .si).toNat+(prep.regs .cx).toNat < 65536 := by
    rw [sourceNat,countNat]; omega
  have destinationBound : (prep.regs .di).toNat+(prep.regs .cx).toNat < 65536 := by
    rw [destinationNat,countNat]; omega
  have apart : ∀ i, i < (prep.regs .cx).toNat →
      p ≠ physical 0x7c0 (prep.regs .di)+BitVec.ofNat 20 i := by
    intro i inside equal
    have number := congrArg BitVec.toNat equal
    rw [prepDi] at number
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at number
    rw [physical_boot_toNat,encodeCell_toNat (by omega)] at number
    rw [countNat] at inside
    rcases outside with low | high <;> omega
  have frame := repMovsbData_frame prep direction prepDs prepEs sourceBound destinationBound apart
  have outMemory : (gcMove4 prep).memory = (repMovsbData prep).memory := by
    change (execute .repMovsb 2 prep).memory = _
    rw [execute_repMovsb]
    rfl
  rw [outMemory,frame,memory]

private theorem rep_register_frame (count : Nat) (st : State) (reg : Reg)
    (si : reg ≠ .si) (di : reg ≠ .di) (cx : reg ≠ .cx) :
    (repMovsbLoop count st).regs reg = st.regs reg := by
  induction count generalizing st with
  | zero => rfl
  | succ n ih =>
    change (repMovsbLoop n (setReg (movsbData st) .cx (st.regs .cx-1))).regs reg = _
    rw [ih]
    simp only [setReg,if_neg cx,movsbData,if_neg di,if_neg si,setMemory]

/-- Relocation and its saved-environment/return POPs preserve every other
register, including BX and the current word in BP. Interpreting BP as a
keyboard cache or an Intern length is a separate I/O-state relation. -/
theorem gc_move_register_frame (st : State) (reg : Reg)
    (cx : reg ≠ .cx) (dx : reg ≠ .dx) (di : reg ≠ .di)
    (si : reg ≠ .si) (sp : reg ≠ .sp) :
    (gcMove4 (gcMovePrep4 st)).regs reg = st.regs reg := by
  let prep := gcMovePrep4 st
  have endpoint : (gcMove4 prep).regs reg = (gcMove1 prep).regs reg := by
    simp only [gcMove4,gcMove3,gcMove2,execute,writeOperand,setReg,setIp,
      if_neg sp,if_neg dx,if_neg cx]
  have copied : (gcMove1 prep).regs reg = prep.regs reg := by
    rw [gcMove1,execute_repMovsb]
    exact rep_register_frame _ prep reg si di cx
  exact endpoint.trans (copied.trans (gc_move_prep_reg_frame st reg di dx cx))

theorem gc_move_segments (st : State) :
    (gcMove4 (gcMovePrep4 st)).segments = st.segments := by
  change (execute .repMovsb 2 (gcMovePrep4 st)).segments = _
  rw [execute_repMovsb]
  exact (repMovsbData_segments (gcMovePrep4 st)).trans (gc_move_prep_segments st)

theorem gc_move_direction (st : State) :
    (gcMove4 (gcMovePrep4 st)).flags.direction = st.flags.direction := by
  change (execute .repMovsb 2 (gcMovePrep4 st)).flags.direction = _
  rw [execute_repMovsb]
  change (repMovsbData (gcMovePrep4 st)).flags.direction = _
  rw [repMovsbData_flags]
  exact gc_move_prep_direction st

/-- Before any scratch allocation, staging is the ordinary machine heap
representation: its entire domain is below the scratch base. -/
theorem stagedHeap_initial_machineHeap {st : State} {h : Heap} {mark base : Nat}
    (heap : StagedHeap st h mark base base) : MachineHeap st h base := by
  refine ⟨heap.ds,heap.capacity,heap.frontier,heap.domain,heap.children,?_⟩
  intro a u v cell
  simpa only [if_pos (heap.domain a u v cell)] using heap.encoded a u v cell

/-- The complete fixed-image collection continuation starts at POP DX, rather
than assuming that the caller has already established the GC convention. Its
actual prelude, recursive body, and relocation tail return the exact heap-aware
Lisp collection result, retain its value, restore the saved environment word,
and return to the evaluator's original caller. -/
theorem gc_collection_lisp_refines {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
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
        out.regs reg = st.regs reg) := by
  have initial := initial_stagedHeap heap order
  obtain ⟨callSteps,callHeap,callCode,callIp⟩ := gc_call_runtime initial loaded entry cs ss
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
  obtain ⟨r,body,bodySteps,copied,post,lower,upper⟩ := gc_machine_value_refines calledHeap ordered value order
    callCode callIp env calledRoot bound (by rw [callSp]; exact stack)
    (by rw [callSp]; omega) capacity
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
  obtain ⟨tailTrace,tailHeap,tailReturn,tailEnvironment,tailSp,tailAx⟩ := gc_move_tail_refines moveHeap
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
  let out := gcMove4 (gcMovePrep4 body)
  refine ⟨r,out,(4+bodySteps)+8,copied,(callSteps.append post.trace).append tailSteps,
    logical,represented,result,mapped_ptr_bound post.heap.order post.heap.lower post.rootBound post.rootAllowed,
    tree,agree,tailReturn.trans callerWord,
    tailEnvironment.trans environmentWord,?_,?_,?_,?_,?_⟩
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

/-- A valid initial Lisp heap yields a valid final Lisp heap as well as the
exact collection result and actual machine return. All final invariants come
from the copier and compaction proofs, rather than being postulated. -/
theorem gc_collection_valid_lisp_refines {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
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
        out.regs reg = st.regs reg) := by
  obtain ⟨r,out,steps,copied,trace,logical,represented,result,resultBound,tree,agree,
    returned,environment,stackResult,outsideFrame,segments,direction,registers⟩ := gc_collection_lisp_refines heap valid.ordered value order
      loaded entry cs ss es bx forward root bound savedMark stack stackUpper capacity
  exact ⟨r,out,steps,trace,represented,copy_compact_heap_invariant copied valid order,
    resultBound,result,tree,logical,agree,returned,environment,stackResult,outsideFrame,segments,direction,registers⟩

/-- The complete collection frame protects every byte of every interned
symbol below the resource stack floor, including symbols beyond byte 512. -/
theorem gc_collection_frame_symbol_byte {st out : State} {mark finalNext depth symbolEnd offset : Nat}
    (frame : ∀ address, CollectionOutside st mark finalNext depth address → out.memory address=st.memory address)
    (segments : out.segments = st.segments) (ds : st.segments .ds = 0x7c0)
    (symbols : symbolEnd ≤ (st.regs .sp).toNat-4*depth) (inside : offset < symbolEnd) :
    out.memory (physical (out.segments .ds) (BitVec.ofNat 16 offset)) =
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset)) := by
  rw [segments]
  apply frame
  apply Or.inl
  rw [ds,physical_boot_toNat]
  have bound := (st.regs .sp).isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- The complete GC frame and its stated stack budget preserve every fixed
instruction byte. This supplies the code invariant needed by the evaluator's
next operation; the output loaded-code fact is derived, not assumed. -/
theorem gc_collection_frame_runtime_code {st out : State} {mark finalNext depth : Nat}
    (loaded : RuntimeCodeLoaded st)
    (frame : ∀ address, CollectionOutside st mark finalNext depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (cs : st.segments .cs = 0x7c0)
    (stack : 512+4*depth ≤ (st.regs .sp).toNat) : RuntimeCodeLoaded out := by
  intro i inside
  change (out.memory (physical (out.segments .cs) (BitVec.ofNat 16 i))).toNat = binaryByte i
  rw [segments]
  have outside : CollectionOutside st mark finalNext depth
      (physical (st.segments .cs) (BitVec.ofNat 16 i)) := by
    apply Or.inl
    rw [cs,physical_boot_toNat]
    have bound := (st.regs .sp).isLt
    simp only [BitVec.toNat_ofNat]
    omega
  rw [frame _ outside]
  exact loaded i inside

/-- Every caller word above the consumed saved-mark slot survives the whole
prelude, recursive copy and relocation. Both bytes come from the proved full
write footprint, with explicit nonwrapping stack offsets. -/
theorem gc_collection_frame_caller_word {st out : State} {mark finalNext depth : Nat}
    (frame : ∀ address, CollectionOutside st mark finalNext depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (ss : st.segments .ss = 0x7c0)
    {offset : Word} (above : (st.regs .sp).toNat+2 ≤ offset.toNat)
    (upper : offset.toNat+1 < 32768) :
    loadWord out .ss offset = loadWord st .ss offset := by
  let p := physical (st.segments .ss) offset
  have point : p.toNat = 31744+offset.toNat := by
    change (physical (st.segments .ss) offset).toNat = _
    rw [ss,physical_boot_toNat]
  have next : (p+1).toNat = p.toNat+1 := address_next_toNat (by omega)
  have firstOutside : CollectionOutside st mark finalNext depth p :=
    Or.inr (Or.inl ⟨by omega,by omega⟩)
  have nextOutside : CollectionOutside st mark finalNext depth (p+1) :=
    Or.inr (Or.inl ⟨by omega,by omega⟩)
  unfold loadWord read16
  rw [segments]
  change BitVec.ofNat 16 ((out.memory p).toNat+256*(out.memory (p+1)).toNat) = _
  rw [frame p firstOutside,frame (p+1) nextOutside]

end SectorLisp.X86

#print axioms SectorLisp.X86.stagedHeap_initial_machineHeap
#print axioms SectorLisp.X86.gc_collection_lisp_refines

#print axioms SectorLisp.X86.gc_collection_valid_lisp_refines

#print axioms SectorLisp.X86.gc_move_heap_byte_frame

#print axioms SectorLisp.X86.gc_move_register_frame
#print axioms SectorLisp.X86.gc_move_segments
#print axioms SectorLisp.X86.gc_move_direction

#print axioms SectorLisp.X86.gc_collection_frame_symbol_byte
#print axioms SectorLisp.X86.gc_collection_frame_runtime_code
#print axioms SectorLisp.X86.gc_collection_frame_caller_word
