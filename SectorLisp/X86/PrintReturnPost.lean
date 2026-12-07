import SectorLisp.X86.PrintCharacterBios
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- A caller-relative footprint for finite printer execution. The reserve
is an explicit stack-byte budget; bytes above the caller SP are protected
for every budget, retaining caller words and previously saved list tails. -/
def PrintBootProtected (reserve : Nat) (before : State) (point : Address) : Prop :=
  31744≤point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+((before.regs .sp).toNat-reserve) ∨
      31744+(before.regs .sp).toNat≤point.toNat)

/-- Shared actual return shape for atom/list procedures. SI is intentionally
not a preserved register: names consume bytes and list traversal restores
tails. Expected raw registers and requests occur only in the proved post. -/
structure PrintReturnPost (printContext : PrintContext) (reserve : Nat)
    (outRegisters : PrintRegisters) (requests : List TeletypeRequest)
    (before out : State) (world after : BiosWorld) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  pair : printRegistersOf out=outRegisters
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintBootProtected reserve before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++requests

/-- A larger explicit reserve weakens protection, without asserting any
additional machine execution or firmware behavior. -/
theorem print_return_reserve_weaken {context : PrintContext} {small large : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} (post : PrintReturnPost context small registers requests before out world after)
    (budget : small≤large) : PrintReturnPost context large registers requests before out world after := by
  refine ⟨post.returned,post.stack,post.pair,post.context,post.code,post.segments,
    post.direction,post.interrupt,post.trap,post.registers,?_,post.queue,post.teletype⟩
  intro point protection
  apply post.bytes point
  rcases protection with ⟨boot,bound,outside⟩
  refine ⟨boot,bound,?_⟩
  rcases outside with left | right
  · exact Or.inl (by omega)
  · exact Or.inr right

/-- The actual byte frame preserves every upper saved word, independently
of the selected budget and the object printed by a recursive call. -/
theorem print_return_caller_word {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} (post : PrintReturnPost context reserve registers requests before out world after)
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

private theorem print_return_heap_field {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} (post : PrintReturnPost context reserve registers requests before out world after)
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
theorem print_return_heap {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} {heap : Heap} {next : Nat} (rep : MachineHeap before heap next)
    (post : PrintReturnPost context reserve registers requests before out world after)
    (upper : (before.regs .sp).toNat+1<32768) : MachineHeap out heap next := by
  refine ⟨(congrFun post.segments .ds).trans rep.ds,rep.capacity,
    (post.registers .cx (by decide) (by decide) (by decide) (by decide)).trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr defined
  have bound : address<8192 := Nat.lt_trans (rep.domain address car cdr defined) rep.capacity
  have first := print_return_heap_field post rep.ds upper bound 0 (by decide)
  have second := print_return_heap_field post rep.ds upper bound 2 (by decide)
  have carWord : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by
    simpa using first
  exact ⟨carWord.trans (rep.encoded address car cdr defined).1,
    second.trans (rep.encoded address car cdr defined).2⟩

/-- A common name extent below the budget remains represented after any
finite atom/list return with this actual byte frame. -/
theorem print_return_name {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before out : State}
    {world after : BiosWorld} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (ds : before.segments .ds=0x7c0)
    (post : PrintReturnPost context reserve registers requests before out world after)
    (separate : offset+name.length<(before.regs .sp).toNat-reserve) : SymbolName out offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [post.segments]
  have bounded := represented.bound
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_return_reserve_weaken
#print axioms SectorLisp.X86.print_return_caller_word
#print axioms SectorLisp.X86.print_return_heap
#print axioms SectorLisp.X86.print_return_name
