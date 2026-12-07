import SectorLisp.X86.PrintArgumentsReturnPost
import SectorLisp.X86.PrintMachineForward

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The actual three-instruction dispatch keeps the entire resource
budget and both raw output registers. SI/DI are the actual exchanged words. -/
theorem print_arguments_dispatch_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {reserve : Nat} {before : State}
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (auxiliary : Bool) (world : BiosWorld) :
    PrintMachineResources context semantic names reserve (printArgumentsBranch auxiliary before) ∧
    printRegistersOf (printArgumentsBranch auxiliary before)=printRegistersOf before := by
  have actual := print_arguments_dispatch_execution resources.code entry auxiliary world
  have post := actual.2.2.2.1
  have heap : MachineHeap (printArgumentsBranch auxiliary before) semantic.data.heap semantic.data.next := by
    refine ⟨(congrFun post.segments .ds).trans resources.heap.ds,resources.heap.capacity,
      (post.registers .cx (by decide) (by decide)).trans resources.heap.frontier,
      resources.heap.domain,resources.heap.children,?_⟩
    intro address car cdr cell
    simpa only [MachineCell,loadWord,post.memory,post.segments] using resources.heap.encoded address car cdr cell
  have bx := post.registers .bx (by decide) (by decide)
  have contextRep : PrintContextRep context (printArgumentsBranch auxiliary before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  constructor
  · refine ⟨actual.2.2.1,heap,(congrFun post.segments .cs).trans resources.cs,
      (congrFun post.segments .ss).trans resources.ss,post.direction.trans resources.direction,
      bx.trans resources.bx,contextRep,?_,?_,?_⟩
    · rw [post.registers .sp (by decide) (by decide)]
      exact resources.lower
    · rw [post.registers .sp (by decide) (by decide)]
      exact resources.upper
    · intro offset name lookup
      have original := resources.symbols offset name lookup
      refine ⟨?_,?_⟩
      · apply symbolName_frame original.1
        intro i inside
        rw [post.segments,post.memory]
      · rw [post.registers .sp (by decide) (by decide)]
        exact original.2
  · unfold printRegistersOf
    rw [post.registers .ax (by decide) (by decide),post.registers .dx (by decide) (by decide)]

/-- Lift an object return across the event-free argument dispatch, with
DI equal to the original SI instead of the original DI. -/
theorem print_arguments_dispatch_return {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world after : BiosWorld} (entry : PrintArgumentsControlPost before middle)
    (run : PrintReturnPost context reserve registers requests middle out world after) :
    PrintArgumentsReturnPost context reserve registers requests before out world after := by
  have stack := entry.registers .sp (by decide) (by decide)
  have caller : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    unfold loadWord
    rw [stack,entry.segments,entry.memory]
  refine ⟨run.returned.trans caller,by rw [run.stack,stack],run.pair,
    (run.registers .di (by decide) (by decide) (by decide) (by decide)).trans entry.marker,
    run.context,run.code,run.segments.trans entry.segments,run.direction.trans entry.direction,
    run.interrupt.trans entry.interrupt,run.trap.trans entry.trap,
    (fun reg notAx notDx notSi notDi notSp => (run.registers reg notAx notDx notSi notSp).trans
      (entry.registers reg notSi notDi)),?_,run.queue,run.teletype⟩
  intro point protection
  have middleProtected : PrintBootProtected reserve middle point := by
    unfold PrintBootProtected
    rw [stack]
    exact protection
  exact (run.bytes point middleProtected).trans (congrFun entry.memory point)

/-- Nonzero marker derives the actual JNE170 target and executes the full
finite object printer without an initial CR or a supplied machine child. -/
theorem print_arguments_nonempty_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} {before : State} {world : BiosWorld}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (nonzero : before.regs .si ≠ 0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (auxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  have actual := print_arguments_dispatch_execution resources.code entry auxiliary world
  have post := actual.2.2.2.1
  have prepared := print_arguments_dispatch_resources resources entry auxiliary world
  have target : (printArgumentsBranch auxiliary before).ip=170 := by
    simpa only [if_neg nonzero] using actual.2.2.2.2
  obtain ⟨count,out,after,bios,returned,heap⟩ := print_object_machine_forward environment meaning
    (printArgumentsBranch auxiliary before) world prepared.1 target (post.source.trans source) bound
      (prepared.2.trans pair)
  have fullBios : BiosExecution (3+count) before out world after (requests.map BiosEvent.teletype) := by
    simpa only [List.nil_append] using bios_execution_append actual.2.1 bios
  exact ⟨3+count,out,after,bios_execution_steps fullBios,fullBios,
    print_arguments_dispatch_return post returned,heap⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_dispatch_resources
#print axioms SectorLisp.X86.print_arguments_dispatch_return
#print axioms SectorLisp.X86.print_arguments_nonempty_execution
