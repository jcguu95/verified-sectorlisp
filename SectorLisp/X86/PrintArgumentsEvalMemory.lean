import SectorLisp.X86.PrintArgumentsReturnPost
import SectorLisp.X86.ApplyProcedurePost

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The actual byte frame preserves every upper saved word, independently
of the selected budget and the object printed by a recursive call. -/
theorem print_arguments_return_caller_word {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (ss : before.segments .ss=0x7c0) {offset : Word}
    (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord out .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ss) offset)
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ss) offset+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

private theorem print_arguments_return_heap_field {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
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

/-- All allocated fields and CX follow from the upper-byte frame; no heap
postcondition is supplied by a child procedure or firmware witness. -/
theorem print_arguments_return_heap {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} {heap : Heap} {next : Nat} (rep : MachineHeap before heap next)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (upper : (before.regs .sp).toNat+1<32768) : MachineHeap out heap next := by
  refine ⟨(congrFun post.segments .ds).trans rep.ds,rep.capacity,
    (post.registers .cx (by decide) (by decide) (by decide) (by decide) (by decide)).trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr defined
  have bound : address<8192 := Nat.lt_trans (rep.domain address car cdr defined) rep.capacity
  have first := print_arguments_return_heap_field post rep.ds upper bound 0 (by decide)
  have second := print_arguments_return_heap_field post rep.ds upper bound 2 (by decide)
  have carWord : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by
    simpa using first
  exact ⟨carWord.trans (rep.encoded address car cdr defined).1,
    second.trans (rep.encoded address car cdr defined).2⟩

/-- The finite PRINT byte budget protects all four bytes of each represented
atomic field. BP is preserved despite SI/DI exchange and AX/DX output changes. -/
theorem print_arguments_eval_memory {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} {semantic : AssemblyLisp.EvalState}
    (rep : EvalMemoryRep semantic before)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve) : EvalMemoryRep semantic out := by
  refine ⟨print_arguments_return_heap rep.heap post upper,?_,
    (post.registers .bp (by decide) (by decide) (by decide) (by decide) (by decide)).trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun post.segments .ds)
  · intro symbol car cdr defined distance field
    have extent := fields symbol car cdr defined
    have bounded := (rep.atomic symbol car cdr defined).1
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
  · intro symbol car cdr defined
    exact (rep.atomic symbol car cdr defined).2.1

/-- PRINT's exact raw AX must encode the semantic result. Its full memory
and upper saved words then satisfy Apply's unchanged procedure contract. -/
theorem print_arguments_apply_post {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} {semantic : AssemblyLisp.EvalState} {result : Ptr}
    (rep : EvalMemoryRep semantic before)
    (post : PrintArgumentsReturnPost context reserve registers requests before out world after)
    (ss : before.segments .ss=0x7c0) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-reserve)
    (resultWord : registers.ax=encodePtr result) (resultBound : PtrInHeap semantic.data.next result) :
    ApplyProcedurePost semantic (printedState semantic requests) before out result := by
  have represented := print_arguments_eval_memory rep post upper fields
  have printedRep : EvalMemoryRep (printedState semantic requests) out :=
    ⟨represented.heap,represented.atomic,represented.cache⟩
  refine ⟨printedRep,post.code,(congrArg PrintRegisters.ax post.pair).trans resultWord,
    resultBound,post.returned,post.stack,
    post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide),
    post.segments,post.direction,post.interrupt,post.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bound
    exact print_arguments_return_caller_word post ss above bound
  · intro address old
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_return_caller_word
#print axioms SectorLisp.X86.print_arguments_return_heap
#print axioms SectorLisp.X86.print_arguments_eval_memory
#print axioms SectorLisp.X86.print_arguments_apply_post

