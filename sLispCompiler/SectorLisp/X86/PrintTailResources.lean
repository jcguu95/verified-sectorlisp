import SectorLisp.X86.PrintMachineResources
import SectorLisp.X86.PrintListTailTyped

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The tail dispatcher writes no memory. A parent budget covering the
head's reserve+4 therefore remains protected after head return and dispatch. -/
theorem print_tail_bytes_from_head {context : PrintContext} {parentReserve headReserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {saved : Word}
    {origin middle out : State} {world between : BiosWorld}
    (head : PrintListHeadPost context headReserve registers requests saved origin middle world between)
    (tail : PrintListTailPost middle out) (budget : headReserve+4≤parentReserve)
    {point : Address} (protection : PrintBootProtected parentReserve origin point) :
    out.memory point=origin.memory point := by
  rw [tail.memory]
  apply head.bytes point
  rcases protection with ⟨boot,bound,outside⟩
  refine ⟨boot,bound,?_⟩
  rcases outside with left | right
  · exact Or.inl (by omega)
  · exact Or.inr right

/-- A proved head post and actual tail post restore the parent's independent
resources. All names and NUL bytes come from the original memory frame;
there is no separately assumed successor-resource predicate. -/
theorem print_tail_resources_from_posts {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {parentReserve headReserve : Nat} {registers : PrintRegisters}
    {requests : List TeletypeRequest} {saved : Word} {origin middle out : State} {world between : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (head : PrintListHeadPost context headReserve registers requests saved origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (tail : PrintListTailPost middle out) (code : RuntimeCodeLoaded out)
    (stack : out.regs .sp=origin.regs .sp) (budget : headReserve+4≤parentReserve) :
    PrintMachineResources context semantic names parentReserve out := by
  have bx : out.regs .bx=middle.regs .bx := tail.registers .bx (by decide) (by decide) (by decide)
  have contextRep : PrintContextRep context out := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using head.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using head.context.color
  refine ⟨code,print_list_tail_heap headHeap tail,
    (congrFun tail.segments .cs).trans ((congrFun head.segments .cs).trans resources.cs),
    (congrFun tail.segments .ss).trans ((congrFun head.segments .ss).trans resources.ss),
    tail.direction.trans (head.direction.trans resources.direction),
    bx.trans ((head.registers .bx (by decide) (by decide) (by decide) (by decide)).trans resources.bx),
    contextRep,?_,?_,?_⟩
  · rw [stack]
    exact resources.lower
  · rw [stack]
    exact resources.upper
  · intro offset name lookup
    have represented := resources.symbols offset name lookup
    refine ⟨?_,?_⟩
    · apply symbolName_frame represented.1
      intro i inside
      rw [tail.segments,head.segments]
      have bound := represented.1.bound
      have point : (physical (origin.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=31744+offset+i := by
        rw [resources.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      exact print_tail_bytes_from_head head tail budget
        ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by have extent := represented.2; rw [point]; omega)⟩
    · rw [stack]
      exact represented.2

/-- Actual POP/sign/NIL dispatch derives the resources needed by any of its
three successor branches. The only prior boundary is the already proved
head post/heap, supplied by recursive composition rather than a stage oracle. -/
theorem print_tail_resources_execution {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {parentReserve headReserve : Nat} {registers : PrintRegisters}
    {requests : List TeletypeRequest} {origin middle : State} {world between : BiosWorld} {tail : Ptr}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (head : PrintListHeadPost context headReserve registers requests (encodePtr tail) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (tailBound : PtrInHeap semantic.data.next tail) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve) (auxiliary : Bool) :
    ArchitectureCore.Steps (printListTailCount tail) middle (printListTailState auxiliary middle tail) ∧
    BiosExecution (printListTailCount tail) middle (printListTailState auxiliary middle tail) between between [] ∧
    PrintMachineResources context semantic names parentReserve (printListTailState auxiliary middle tail) ∧
    PrintListTailPost middle (printListTailState auxiliary middle tail) ∧
    (printListTailState auxiliary middle tail).ip=printListTailTarget tail ∧
    (printListTailState auxiliary middle tail).regs .sp=origin.regs .sp ∧
    (printListTailState auxiliary middle tail).regs .si=encodePtr tail := by
  have lower : 524≤(origin.regs .sp).toNat := by
    have original := resources.lower
    omega
  have run := print_list_tail_from_head head headHeap tailBound lower auxiliary
  have post := run.2.2.2.2.1
  have stack := run.2.2.2.2.2.2.1
  have successor := print_tail_resources_from_posts resources head headHeap post run.2.2.1 stack budget
  exact ⟨run.1,run.2.1,successor,post,run.2.2.2.2.2.1,stack,run.2.2.2.2.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_tail_bytes_from_head
#print axioms SectorLisp.X86.print_tail_resources_from_posts
#print axioms SectorLisp.X86.print_tail_resources_execution
