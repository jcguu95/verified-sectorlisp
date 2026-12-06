import SectorLisp.X86.PutCharBiosCall
import SectorLisp.X86.AssemblyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem put_char_heap_field {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    (layout : InterruptLayout before) (post : PutCharBiosPost before out request world after)
    (ds : before.segments .ds=0x7c0) {address : Nat} (bound : address<8192)
    (distance : Nat) (field : distance≤2) :
    loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance)=
      loadWord before .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have point : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat=64512+4*address+distance := by
    rw [ds,cellField_toNat bound distance field]
  have next : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat=64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have upper := layout.upper
  have first := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- Actual serviced teletype return retains the whole allocated heap and
cache. Atomic read extents must lie below the true six-byte INT slot; their
unchanged bytes do not stand in for their independent child-pointer bounds. -/
theorem put_char_bios_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    {request : TeletypeRequest} {world after : BiosWorld}
    (rep : EvalMemoryRep semantic before) (layout : InterruptLayout before)
    (post : PutCharBiosPost before out request world after)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-6) :
    EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(congrFun post.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun post.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    have bound : address<8192 := Nat.lt_trans (rep.heap.domain address car cdr defined) rep.heap.capacity
    have first := put_char_heap_field layout post rep.heap.ds bound 0 (by decide)
    have second := put_char_heap_field layout post rep.heap.ds bound 2 (by decide)
    have carFrame : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by simpa using first
    exact ⟨carFrame.trans (rep.heap.encoded address car cdr defined).1,
      second.trans (rep.heap.encoded address car cdr defined).2⟩
  · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun post.segments .ds)
    · intro symbol car cdr defined distance field
      have extent := fields symbol car cdr defined
      have bounded := (rep.atomic symbol car cdr defined).1
      have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=31744+symbol+distance := by
        rw [rep.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1

/-- Runtime instructions lie below the INT save slot derived from SP≥518.
The returned CS is proved by actual saved-word/IRET reads in the call theorem. -/
theorem put_char_bios_code {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    (layout : InterruptLayout before) (post : PutCharBiosPost before out request world after)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0) : RuntimeCodeLoaded out := by
  intro i inside
  have point : (physical (before.segments .cs) (BitVec.ofNat 16 i)).toNat=31744+i := by
    rw [cs,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have lower := layout.lower
  rw [post.segments,post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩]
  exact code i inside

/-- Caller words at and above the original SP survive the real INT save
below SP and the independent firmware protected-byte frame. -/
theorem put_char_bios_caller_word {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    (layout : InterruptLayout before) (post : PutCharBiosPost before out request world after)
    {offset : Word} (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord out .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by rw [layout.ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ss) offset)
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ss) offset+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_bios_eval_memory
#print axioms SectorLisp.X86.put_char_bios_code
#print axioms SectorLisp.X86.put_char_bios_caller_word
