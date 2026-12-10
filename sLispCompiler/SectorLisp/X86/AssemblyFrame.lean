import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.GcCollection
import SectorLisp.X86.ArchitectureCore

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def AtomicBytesFrame (view : Nat → Option Cell) (before after : State) : Prop :=
  ∀ symbol car cdr, view symbol = some (car,cdr) → ∀ distance : Nat, distance ≤ 3 →
    after.memory (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance))) =
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance)))

private theorem atomic_address_successor {symbol distance : Nat}
    (bound : symbol+3 < 32768) (field : distance ≤ 2) :
    physical 0x7c0 (BitVec.ofNat 16 (symbol+distance))+1 =
      physical 0x7c0 (BitVec.ofNat 16 (symbol+distance+1)) := by
  have address : (physical 0x7c0 (BitVec.ofNat 16 (symbol+distance))).toNat =
      31744+symbol+distance := by
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [address_next_toNat (by rw [address]; omega),address,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem atomic_word_frame {view : Nat → Option Cell} {before after : State}
    {symbol : Nat} {car cdr : Ptr} (defined : view symbol = some (car,cdr))
    (bound : symbol+3 < 32768) (ds : before.segments .ds = 0x7c0)
    (dsFrame : after.segments .ds = before.segments .ds)
    (frame : AtomicBytesFrame view before after) (distance : Nat) (field : distance ≤ 2) :
    loadWord after .ds (encodePtr (.atom symbol)+BitVec.ofNat 16 distance) =
      loadWord before .ds (encodePtr (.atom symbol)+BitVec.ofNat 16 distance) := by
  have encoded : encodePtr (.atom symbol)+BitVec.ofNat 16 distance =
      BitVec.ofNat 16 (symbol+distance) := by
    unfold encodePtr
    rw [BitVec.ofNat_add_ofNat]
  have first := frame symbol car cdr defined distance (by omega)
  rw [ds] at first
  have second : after.memory (physical 0x7c0 (BitVec.ofNat 16 (symbol+distance+1))) =
      before.memory (physical 0x7c0 (BitVec.ofNat 16 (symbol+distance+1))) := by
    simpa [ds,Nat.add_assoc] using frame symbol car cdr defined (distance+1) (by omega)
  unfold loadWord read16
  rw [dsFrame,encoded,ds,atomic_address_successor bound field,first,second]

/-- Actual preservation of all four bytes preserves the atomic semantic
view. Its result-pointer bounds are tracked separately when the heap frontier
changes, rather than inferred from unchanged bytes alone. -/
theorem atomic_fields_frame {view : Nat → Option Cell} {before after : State} {oldNext newNext : Nat}
    (represented : AtomicFieldsRep view before oldNext)
    (ds : before.segments .ds = 0x7c0)
    (dsFrame : after.segments .ds = before.segments .ds)
    (frame : AtomicBytesFrame view before after)
    (children : ∀ symbol car cdr, view symbol = some (car,cdr) →
      PtrInHeap newNext car ∧ PtrInHeap newNext cdr) : AtomicFieldsRep view after newNext := by
  intro symbol car cdr defined
  have old := represented symbol car cdr defined
  refine ⟨old.1,children symbol car cdr defined,?_,?_⟩
  · have first := atomic_word_frame defined old.1 ds dsFrame frame 0 (by decide)
    have words : loadWord after .ds (encodePtr (.atom symbol)) =
        loadWord before .ds (encodePtr (.atom symbol)) := by simpa using first
    exact words.trans old.2.2.1
  · exact (atomic_word_frame defined old.1 ds dsFrame frame 2 (by decide)).trans old.2.2.2

/-- The true four-byte Cons footprint is above every represented atomic
field. This frame protects the symbol/NIL reads, not just the code bytes. -/
theorem cons_atomic_bytes {view : Nat → Option Cell} {st : State} {next : Nat}
    (represented : AtomicFieldsRep view st next) (layout : ConsLayout st) :
    AtomicBytesFrame view st (cons6 st) := by
  intro symbol car cdr defined distance field
  have bound := (represented symbol car cdr defined).1
  apply cons_interval_frame layout
  apply Or.inl
  rw [layout.ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  have lower := layout.heapLower
  omega

/-- Composition of actual Cons stores with the evaluator representation.
All old atomic fields and the raw BP word survive the real operation. -/
theorem eval_memory_cons {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (layout : ConsLayout st)
    (room : semantic.data.next+1 < 8192) {p q : Ptr}
    (car : st.regs .di = encodePtr p) (cdr : st.regs .ax = encodePtr q)
    (pBound : PtrInHeap semantic.data.next p) (qBound : PtrInHeap semantic.data.next q) :
    EvalMemoryRep (AssemblyLisp.alloc semantic p q) (cons6 st) := by
  refine ⟨cons_machineHeap rep.heap layout room car cdr pBound qBound,?_,?_⟩
  · apply atomic_fields_frame rep.atomic rep.heap.ds (by rfl) (cons_atomic_bytes rep.atomic layout)
    intro symbol a b defined
    have children := (rep.atomic symbol a b defined).2.1
    have nextLower : semantic.data.next ≤ (AssemblyLisp.alloc semantic p q).data.next := by
      change semantic.data.next ≤ semantic.data.next+1
      omega
    exact ⟨ptrInHeap_mono nextLower children.1,ptrInHeap_mono nextLower children.2⟩
  · rw [cons6_regs]
    exact rep.cache

/-- Allocation is both a real fixed-byte trace in the extended model and an
evaluator-state operation. The frontier/result word and saved return address
are derived from the real six instructions, including RET. -/
theorem eval_cons_execution {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 240)
    (layout : ConsLayout st) (room : semantic.data.next+1 < 8192) {p q : Ptr}
    (car : st.regs .di = encodePtr p) (cdr : st.regs .ax = encodePtr q)
    (pBound : PtrInHeap semantic.data.next p) (qBound : PtrInHeap semantic.data.next q) :
    ArchitectureCore.Steps 6 st (cons6 st) ∧
    EvalMemoryRep (AssemblyLisp.alloc semantic p q) (cons6 st) ∧
    (cons6 st).regs .ax = encodePtr (.cell semantic.data.next) ∧
    (cons6 st).ip = loadWord st .ss (st.regs .sp) := by
  have space := cons_space_of_layout layout
  exact ⟨ArchitectureCore.core_steps_lift (cons_runtime_steps loaded entry space),
    eval_memory_cons rep layout room car cdr pBound qBound,
    (cons6_regs st .ax).trans rep.heap.frontier,cons_return space⟩

private theorem old_ptr_new_bound {p : Ptr} {oldNext mark newNext : Nat}
    (bounded : PtrInHeap oldNext p) (old : OldPtr mark p) (order : mark ≤ newNext) :
    PtrInHeap newNext p := by
  cases p with
  | atom symbol => exact bounded
  | cell address => change address < newNext; change address < mark at old; omega

/-- The whole-collection byte frame protects the actual atomic field bytes
below the resource stack floor. Old field pointers remain valid even though
collection may reduce the heap frontier. -/
theorem gc_atomic_fields {view : Nat → Option Cell} {st out : State}
    {oldNext mark scratchEnd newNext depth symbolEnd : Nat}
    (represented : AtomicFieldsRep view st oldNext)
    (fields : ∀ symbol car cdr, view symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr mark car ∧ OldPtr mark cdr)
    (order : mark ≤ newNext)
    (frame : ∀ address, CollectionOutside st mark scratchEnd depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (ds : st.segments .ds = 0x7c0)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*depth) :
    AtomicFieldsRep view out newNext := by
  apply atomic_fields_frame represented ds (congrFun segments .ds)
  · intro symbol car cdr defined distance field
    have extent := (fields symbol car cdr defined).1
    have byte := gc_collection_frame_symbol_byte (offset := symbol+distance)
      frame segments ds floor (by omega)
    simpa [segments] using byte
  · intro symbol car cdr defined
    have old := fields symbol car cdr defined
    have bounds := (represented symbol car cdr defined).2.1
    exact ⟨old_ptr_new_bound bounds.1 old.2.1 order,
      old_ptr_new_bound bounds.2 old.2.2 order⟩

/-- Compose the actual collection theorem's output heap, full byte frame,
segments and BP frame. The atomic-view/cache postcondition is proved here;
it is not an extra desired Lisp-result assumption on the environment. -/
theorem eval_memory_collection {semantic : AssemblyLisp.EvalState} {st out : State}
    {heap : Heap} {mark scratchEnd finalNext depth symbolEnd : Nat}
    (rep : EvalMemoryRep semantic st) (outputHeap : MachineHeap out heap finalNext)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr mark car ∧ OldPtr mark cdr)
    (order : mark ≤ finalNext)
    (frame : ∀ address, CollectionOutside st mark scratchEnd depth address →
      out.memory address = st.memory address)
    (segments : out.segments = st.segments) (cache : out.regs .bp = st.regs .bp)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*depth) :
    EvalMemoryRep (AssemblyLisp.collect semantic heap finalNext) out := by
  exact ⟨outputHeap,gc_atomic_fields rep.atomic fields order frame segments rep.heap.ds floor,
    cache.trans rep.cache⟩

/-- The entire real collection theorem now carries the evaluator memory and
raw-cache representation as well. Its resource conditions and full return,
register, byte-frame and logical-value conclusions are retained. The scratch
end used in the byte footprint is distinct from the compacted heap frontier. -/
theorem eval_gc_collection_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {mark symbolEnd : Nat} {p : Ptr} {v : Value}
    (rep : EvalMemoryRep semantic st) (valid : HeapInvariant semantic.data.heap semantic.data.next)
    (value : Represents semantic.data.heap p v) (order : mark ≤ semantic.data.next)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap semantic.data.next p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : semantic.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr mark car ∧ OldPtr mark cdr)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      let heap := C.compactHeap r.heap mark semantic.data.next (r.next-semantic.data.next)
      let next := mark+(r.next-semantic.data.next)
      let relocated := mapPtr (C.renumber mark semantic.data.next) r.root
      ArchitectureCore.Steps steps st out ∧
      EvalMemoryRep (AssemblyLisp.collect semantic heap next) out ∧
      HeapInvariant heap next ∧ PtrInHeap next relocated ∧
      out.regs .ax = encodePtr relocated ∧ Represents heap relocated v ∧
      C.HeapCollect mark semantic.data.heap semantic.data.next p heap next relocated ∧
      OldAgree semantic.data.heap heap mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address →
        out.memory address = st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) := by
  obtain ⟨r,out,steps,trace,outputHeap,outputValid,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,outside,segments,direction,registers⟩ :=
    gc_collection_valid_lisp_refines rep.heap valid value order loaded entry cs ss es bx forward
      root bound savedMark stack stackUpper capacity
  have cache : out.regs .bp = st.regs .bp :=
    registers .bp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have represented := eval_memory_collection rep outputHeap fields
    (by omega) outside segments cache floor
  exact ⟨r,out,steps,ArchitectureCore.core_steps_lift trace,represented,outputValid,
    resultBound,result,tree,logical,agree,returned,environment,stackResult,outside,
    segments,direction,registers⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.atomic_fields_frame
#print axioms SectorLisp.X86.cons_atomic_bytes
#print axioms SectorLisp.X86.eval_memory_cons
#print axioms SectorLisp.X86.eval_cons_execution
#print axioms SectorLisp.X86.gc_atomic_fields
#print axioms SectorLisp.X86.eval_memory_collection
#print axioms SectorLisp.X86.eval_gc_collection_execution
