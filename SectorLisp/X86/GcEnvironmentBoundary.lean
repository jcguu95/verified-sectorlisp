import SectorLisp.X86.GcCollection

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- An environment retained below the collection mark keeps its exact pointer
identity and remains within the compacted frontier. Atom encoding bounds are
carried explicitly, rather than inferred from an arbitrary sixteen-bit word. -/
theorem gc_retained_environment_bound {mark base count : Nat} {environment : Ptr}
    (old : OldPtr mark environment) (bound : PtrInHeap base environment) :
    PtrInHeap (mark+count) environment := by
  cases environment with
  | atom symbol => exact bound
  | cell a =>
    change a < mark at old
    change a < mark+count
    omega

/-- Restoring DX is a machine word fact. Old closure and exact retained-cell
agreement separately establish that this word still denotes the original Lisp
environment value in the resulting heap. -/
theorem gc_environment_from_old_agreement {src dst : Heap}
    {mark base count : Nat} {environment : Ptr} {environmentValue : Value}
    {st out : State} {offset : Word}
    (closed : OldClosed src mark) (agree : OldAgree src dst mark)
    (value : Represents src environment environmentValue)
    (old : OldPtr mark environment) (bound : PtrInHeap base environment)
    (restored : out.regs .dx = loadWord st .ss offset)
    (saved : loadWord st .ss offset = encodePtr environment) :
    out.regs .dx = encodePtr environment ∧
    PtrInHeap (mark+count) environment ∧
    Represents dst environment environmentValue :=
  ⟨restored.trans saved, gc_retained_environment_bound old bound,
    represents_old closed agree value old⟩

/-- The complete machine collection returns both its relocated result and the
unchanged old environment, with their Lisp meanings. Every execution, heap,
caller, and memory-frame fact comes from the complete collection theorem. -/
theorem gc_collection_environment_refines {src : Heap} {mark base : Nat}
    {p environment : Ptr} {v environmentValue : Value} {st : State}
    (heap : MachineHeap st src base) (valid : HeapInvariant src base)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : base+v.cells < 8192)
    (environmentTree : Represents src environment environmentValue)
    (environmentOld : OldPtr mark environment)
    (environmentBound : PtrInHeap base environment)
    (savedEnvironment : loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) = encodePtr environment) :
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
      out.regs .dx = encodePtr environment ∧
      PtrInHeap (mark+(r.next-base)) environment ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) environment environmentValue ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) := by
  obtain ⟨r,out,steps,trace,machine,invariant,rootBound,rootWord,result,logical,
    agreement,returned,restored,outSp,frame,segments,direction,registers⟩ :=
    gc_collection_valid_lisp_refines heap valid value order loaded entry cs ss es bx
      forward root bound savedMark stack stackUpper capacity
  obtain ⟨environmentWord,environmentLive,environmentMeaning⟩ :=
    gc_environment_from_old_agreement (count := r.next-base)
      (heapOrdered_oldClosed valid.ordered mark) agreement environmentTree environmentOld
      environmentBound restored savedEnvironment
  exact ⟨r,out,steps,trace,machine,invariant,rootBound,rootWord,result,logical,
    agreement,returned,environmentWord,environmentLive,environmentMeaning,outSp,frame,
    segments,direction,registers⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_retained_environment_bound
#print axioms SectorLisp.X86.gc_environment_from_old_agreement
#print axioms SectorLisp.X86.gc_collection_environment_refines
