import SectorLisp.X86.InternCopyReturn
import SectorLisp.X86.AssemblyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Actual REP append preserves both physical bytes of every encoded heap
field. This does not require CX to be a heap frontier during REP. -/
theorem intern_copy_heap_field {st : State} {scratch finish length address : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    (bound : address < 8192) (distance : Nat) (field : distance ≤ 2) :
    loadWord (internCopy st) .ds (encodeCell address+BitVec.ofNat 16 distance) =
      loadWord st .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have point : (physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat =
      64512+4*address+distance := by rw [ds,cellField_toNat bound distance field]
  have next : (physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat =
      64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := intern_copy_heap_byte source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)) (by rw [point]; omega)
  have second := intern_copy_heap_byte source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1) (by rw [next]; omega)
  unfold loadWord read16
  rw [(intern_copy_data_frame st).2.1,first,second]

/-- Every defined atomic field has an explicit four-byte extent below the
append start. Its unchanged bytes and child bounds are separate facts. -/
theorem intern_copy_atomic_bytes {st : State} {scratch finish length : Nat} {view : Nat → Option Cell}
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    (fields : ∀ symbol car cdr, view symbol = some (car,cdr) → symbol+3 < finish) :
    AtomicBytesFrame view st (internCopy st) := by
  intro symbol car cdr defined distance field
  have extent := fields symbol car cdr defined
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
      31744+symbol+distance := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (Or.inl (by rw [point]; omega))

/-- Compose the true REP/POP/RET post with an earlier represented memory.
The saved CX equality is a real stack fact established by PUSH189, not a
successful output assumption. Current CX at219 is only the byte count; no
EvalMemoryRep is required for that loop/copy state. The returned heap has
its original frontier, all encoded cells, atomic fields and BP cache. -/
theorem intern_copy_return_eval_memory {semantic : AssemblyLisp.EvalState} {before current out : State}
    {scratch finish length : Nat} (rep : EvalMemoryRep semantic before)
    (memory : current.memory = before.memory) (segments : current.segments = before.segments)
    (cache : current.regs .bp = before.regs .bp)
    (saved : loadWord current .ss (current.regs .sp) = before.regs .cx)
    (source : current.regs .si = BitVec.ofNat 16 scratch) (destination : current.regs .di = BitVec.ofNat 16 finish)
    (count : current.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : current.flags.direction = false) (es : current.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < finish)
    (post : InternCopyReturnPost current out) : EvalMemoryRep semantic out := by
  have ds : current.segments .ds = 0x7c0 := (congrFun segments .ds).trans rep.heap.ds
  have outSegments : out.segments = before.segments := post.segments.trans segments
  have wordFrame : ∀ address distance : Nat, address < 8192 → distance ≤ 2 →
      loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance) =
        loadWord before .ds (encodeCell address+BitVec.ofNat 16 distance) := by
    intro address distance bound field
    have copied := intern_copy_heap_field source destination count forward ds es sourceEnd destinationEnd bound distance field
    have actual : loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance) =
        loadWord (internCopy current) .ds (encodeCell address+BitVec.ofNat 16 distance) := by
      simp only [loadWord,post.memory,post.segments,(intern_copy_data_frame current).2.1]
    exact actual.trans (copied.trans (by simp only [loadWord,memory,segments]))
  refine ⟨?_,?_,(post.registers .bp (by decide) (by decide) (by decide) (by decide)).trans (cache.trans rep.cache)⟩
  · refine ⟨(congrFun outSegments .ds).trans rep.heap.ds,rep.heap.capacity,
      post.restored.trans (saved.trans rep.heap.frontier),rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    have bound : address < 8192 := Nat.lt_trans (rep.heap.domain address car cdr defined) rep.heap.capacity
    have carFrame : loadWord out .ds (encodeCell address) = loadWord before .ds (encodeCell address) := by
      simpa using wordFrame address 0 bound (by decide)
    have cdrFrame := wordFrame address 2 bound (by decide)
    exact ⟨carFrame.trans (rep.heap.encoded address car cdr defined).1,
      cdrFrame.trans (rep.heap.encoded address car cdr defined).2⟩
  · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun outSegments .ds)
    · have copied := intern_copy_atomic_bytes source destination count forward ds es sourceEnd destinationEnd fields
      intro symbol car cdr defined distance field
      have byte := copied symbol car cdr defined distance field
      simpa only [AtomicBytesFrame,post.memory,memory,segments] using byte
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_copy_heap_field
#print axioms SectorLisp.X86.intern_copy_atomic_bytes
#print axioms SectorLisp.X86.intern_copy_return_eval_memory
