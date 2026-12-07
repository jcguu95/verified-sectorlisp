import SectorLisp.X86.PrintTailResources

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The original caller word is above all head save bytes. Actual tail
dispatch changes no memory and restores SP, so closing or another list loop
can ultimately use this same real caller word. -/
theorem print_list_tail_caller_word {context : PrintContext} {headReserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {saved : Word}
    {origin middle out : State} {world between : BiosWorld}
    (head : PrintListHeadPost context headReserve registers requests saved origin middle world between)
    (tail : PrintListTailPost middle out) (stack : out.regs .sp=origin.regs .sp)
    (ss : origin.segments .ss=0x7c0) (upper : (origin.regs .sp).toNat+1<32768) :
    loadWord out .ss (out.regs .sp)=loadWord origin .ss (origin.regs .sp) := by
  have point : (physical (origin.segments .ss) (origin.regs .sp)).toNat=31744+(origin.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (origin.segments .ss) (origin.regs .sp)+1).toNat=
      31744+(origin.regs .sp).toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := head.bytes (physical (origin.segments .ss) (origin.regs .sp))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by simpa only [point])⟩
  have second := head.bytes (physical (origin.segments .ss) (origin.regs .sp)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [stack,tail.segments,head.segments,tail.memory,first,second]

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_tail_caller_word
