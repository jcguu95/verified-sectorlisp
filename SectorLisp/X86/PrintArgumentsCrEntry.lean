import SectorLisp.X86.PrintArgumentsDispatch
import SectorLisp.X86.PrintCharacterResources

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printArgumentsCrEntry (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute false (printArgumentsSiteInstruction .cr) 2
    (printArgumentsBranch auxiliary before)

/-- XCHG changes DI to the original argument marker. The later printer
must preserve this new DI, rather than claiming preservation of original DI. -/
structure PrintArgumentsCrEntryPost (before out : State) : Prop where
  entry : out.ip=167
  character : readByteReg out .al=BitVec.ofNat 8 13
  source : out.regs .si=before.regs .di
  marker : out.regs .di=before.regs .si
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  code : RuntimeCodeLoaded out

/-- Four actual pinned instructions reach CALL167 with AL13 when the
original argument marker is zero. CR/LF output is provided by PutChar149. -/
theorem print_arguments_cr_entry_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=159) (zero : before.regs .si=0) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 4 before (printArgumentsCrEntry auxiliary before) ∧
    BiosExecution 4 before (printArgumentsCrEntry auxiliary before) world world [] ∧
    PrintArgumentsCrEntryPost before (printArgumentsCrEntry auxiliary before) := by
  have dispatchRun := print_arguments_dispatch_execution code entry auxiliary world
  have frame := dispatchRun.2.2.2.1
  have crIp : (printArgumentsBranch auxiliary before).ip=165 := by
    simpa only [if_pos zero] using dispatchRun.2.2.2.2
  have moved := print_arguments_site_execution dispatchRun.2.2.1 .cr crIp false world
  have run : BiosExecution 4 before (printArgumentsCrEntry auxiliary before) world world [] := by
    simpa only [printArgumentsCrEntry,List.nil_append] using
      bios_execution_append dispatchRun.2.1 moved.2
  have target : (printArgumentsCrEntry auxiliary before).ip=167 := by
    change (printArgumentsBranch auxiliary before).ip+2=167
    rw [crIp]
    rfl
  have character : readByteReg (printArgumentsCrEntry auxiliary before) .al=BitVec.ofNat 8 13 :=
    readByteReg_write_same (printArgumentsBranch auxiliary before) .al (BitVec.ofNat 8 13)
  have movedRegisters : ∀ reg, reg ≠ .ax →
      (printArgumentsCrEntry auxiliary before).regs reg=(printArgumentsBranch auxiliary before).regs reg := by
    intro reg notAx
    change (writeByteReg (printArgumentsBranch auxiliary before) .al (BitVec.ofNat 8 13)).regs reg=_
    exact writeByteReg_other_word (printArgumentsBranch auxiliary before) .al (BitVec.ofNat 8 13) reg notAx
  have outCode : RuntimeCodeLoaded (printArgumentsCrEntry auxiliary before) := dispatchRun.2.2.1
  exact ⟨bios_execution_steps run,run,target,character,
    (movedRegisters .si (by decide)).trans frame.source,
    (movedRegisters .di (by decide)).trans frame.marker,frame.memory,frame.segments,
    (fun reg notAx notSi notDi => (movedRegisters reg notAx).trans (frame.registers reg notSi notDi)),
    frame.direction,frame.interrupt,frame.trap,outCode⟩

/-- The event-free entry transports heap, all names and the entire budget
to the real CR call, while retaining its changed DI and untouched DX. -/
theorem print_arguments_cr_entry_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {reserve : Nat} {before : State}
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (zero : before.regs .si=0) (auxiliary : Bool) (world : BiosWorld) :
    PrintArgumentsCrEntryPost before (printArgumentsCrEntry auxiliary before) ∧
    PrintMachineResources context semantic names reserve (printArgumentsCrEntry auxiliary before) := by
  have post := (print_arguments_cr_entry_execution resources.code entry zero auxiliary world).2.2
  have heap : MachineHeap (printArgumentsCrEntry auxiliary before) semantic.data.heap semantic.data.next := by
    refine ⟨(congrFun post.segments .ds).trans resources.heap.ds,resources.heap.capacity,
      (post.registers .cx (by decide) (by decide) (by decide)).trans resources.heap.frontier,
      resources.heap.domain,resources.heap.children,?_⟩
    intro address car cdr cell
    simpa only [MachineCell,loadWord,post.memory,post.segments] using resources.heap.encoded address car cdr cell
  have bx := post.registers .bx (by decide) (by decide) (by decide)
  have contextRep : PrintContextRep context (printArgumentsCrEntry auxiliary before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  refine ⟨post,post.code,heap,(congrFun post.segments .cs).trans resources.cs,
    (congrFun post.segments .ss).trans resources.ss,post.direction.trans resources.direction,
    bx.trans resources.bx,contextRep,?_,?_,?_⟩
  · rw [post.registers .sp (by decide) (by decide) (by decide)]
    exact resources.lower
  · rw [post.registers .sp (by decide) (by decide) (by decide)]
    exact resources.upper
  · intro offset name lookup
    have original := resources.symbols offset name lookup
    refine ⟨?_,?_⟩
    · apply symbolName_frame original.1
      intro i inside
      rw [post.segments,post.memory]
    · rw [post.registers .sp (by decide) (by decide) (by decide)]
      exact original.2

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_cr_entry_execution
#print axioms SectorLisp.X86.print_arguments_cr_entry_resources
