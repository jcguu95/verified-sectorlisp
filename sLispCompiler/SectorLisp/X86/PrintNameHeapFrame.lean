import SectorLisp.X86.PrintNameProcedure

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem print_name_heap_field {context : PrintContext} {before out : State}
    {world after : BiosWorld} {name : List Byte} (post : PrintNamePost context name before out world after)
    (ds : before.segments .ds=0x7c0) (upper : (before.regs .sp).toNat+1<32768)
    {address : Nat} (bound : address<8192) (distance : Nat) (field : distance≤2) :
    loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance)=
      loadWord before .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have point : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat=
      64512+4*address+distance := by
    rw [ds,cellField_toNat bound distance field]
  have next : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat=
      64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- The completed actual name procedure preserves every represented cons
cell and its frontier through the independent upper-byte firmware frame. -/
theorem print_name_heap {context : PrintContext} {before out : State}
    {world after : BiosWorld} {name : List Byte} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (post : PrintNamePost context name before out world after)
    (upper : (before.regs .sp).toNat+1<32768) : MachineHeap out heap next := by
  refine ⟨(congrFun post.segments .ds).trans rep.ds,rep.capacity,
    (post.registers .cx (by decide) (by decide) (by decide) (by decide)).trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr defined
  have bound : address<8192 := Nat.lt_trans (rep.domain address car cdr defined) rep.capacity
  have first := print_name_heap_field post rep.ds upper bound 0 (by decide)
  have second := print_name_heap_field post rep.ds upper bound 2 (by decide)
  have carWord : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by
    simpa using first
  exact ⟨carWord.trans (rep.encoded address car cdr defined).1,
    second.trans (rep.encoded address car cdr defined).2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_heap
