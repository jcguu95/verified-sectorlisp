import SectorLisp.X86.PrintAtomDispatch
import SectorLisp.X86.PrintMachineResources

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printCellListEntry (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute false (printListSiteInstruction .open) 2 (printPointerDispatch auxiliary before)

structure PrintCellEntryPost (before out : State) : Prop where
  entry : out.ip=124
  marker : readByteReg out .al=BitVec.ofNat 8 40
  code : RuntimeCodeLoaded out
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Encoded cell SI determines the actual JS172 target122; MOV122 then
submits '(' and reaches124. AF remains arbitrary and no branch is assumed. -/
theorem print_cell_entry_execution {before : State} {address : Nat} (code : RuntimeCodeLoaded before)
    (entry : before.ip=170) (bound : address<8192) (source : before.regs .si=encodeCell address)
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 3 before (printCellListEntry auxiliary before) ∧
    BiosExecution 3 before (printCellListEntry auxiliary before) world world [] ∧
    PrintCellEntryPost before (printCellListEntry auxiliary before) := by
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  have high : 32768≤(before.regs .si).toNat := by
    rw [source,encodeCell_toNat bound]
    omega
  have sign : (printPointerTest auxiliary before).flags.sign=true := by
    change decide (32768≤(before.regs .si &&& before.regs .si).toNat)=true
    rw [same]
    simp [high]
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  have listIp : (printPointerDispatch auxiliary before).ip=122 := by
    unfold printPointerDispatch
    simp only [execute,conditionHolds,sign,if_true,setIp]
    rw [testIp]
    rfl
  have pointer := print_pointer_dispatch_execution code entry auxiliary world
  have moved := print_list_site_execution pointer.2.1 .open listIp false world
  have run : BiosExecution 3 before (printCellListEntry auxiliary before) world world [] := by
    simpa only [printCellListEntry,printListSiteLength,List.nil_append] using bios_execution_append pointer.1 moved.2
  have target : (printCellListEntry auxiliary before).ip=124 := by
    change (printPointerDispatch auxiliary before).ip+2=124
    rw [listIp]
    rfl
  have marker : readByteReg (printCellListEntry auxiliary before) .al=BitVec.ofNat 8 40 :=
    readByteReg_write_same (printPointerDispatch auxiliary before) .al (BitVec.ofNat 8 40)
  have registers : ∀ reg, reg ≠ .ax → (printCellListEntry auxiliary before).regs reg=before.regs reg := by
    intro reg notAx
    change (writeByteReg (printPointerDispatch auxiliary before) .al (BitVec.ofNat 8 40)).regs reg= _
    exact (writeByteReg_other_word (printPointerDispatch auxiliary before) .al (BitVec.ofNat 8 40) reg notAx).trans
      (congrFun pointer.2.2.registers reg)
  have post : PrintCellEntryPost before (printCellListEntry auxiliary before) :=
    ⟨target,marker,pointer.2.1,pointer.2.2.memory,pointer.2.2.segments,registers,
      pointer.2.2.direction,pointer.2.2.interrupt,pointer.2.2.trap⟩
  exact ⟨bios_execution_steps run,run,post⟩

/-- Cell entry preserves the same explicit resource budget, all names/heap
and DX while producing the real list marker40 and keeping the cell in SI. -/
theorem print_cell_entry_resources {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {reserve address : Nat} {before : State}
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=170) (bound : PtrInHeap semantic.data.next (.cell address))
    (source : before.regs .si=encodeCell address) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 3 before (printCellListEntry auxiliary before) ∧
    BiosExecution 3 before (printCellListEntry auxiliary before) world world [] ∧
    PrintCellEntryPost before (printCellListEntry auxiliary before) ∧
    PrintMachineResources context semantic names reserve (printCellListEntry auxiliary before) ∧
    (printCellListEntry auxiliary before).regs .si=encodeCell address ∧
    (printCellListEntry auxiliary before).regs .dx=before.regs .dx := by
  have addressBound : address<8192 := Nat.lt_trans bound resources.heap.capacity
  have actual := print_cell_entry_execution resources.code entry addressBound source auxiliary world
  have post := actual.2.2
  have heap : MachineHeap (printCellListEntry auxiliary before) semantic.data.heap semantic.data.next := by
    refine ⟨(congrFun post.segments .ds).trans resources.heap.ds,resources.heap.capacity,
      (post.registers .cx (by decide)).trans resources.heap.frontier,resources.heap.domain,resources.heap.children,?_⟩
    intro address car cdr cell
    simpa only [MachineCell,loadWord,post.memory,post.segments] using resources.heap.encoded address car cdr cell
  have bx := post.registers .bx (by decide)
  have contextRep : PrintContextRep context (printCellListEntry auxiliary before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  have next : PrintMachineResources context semantic names reserve (printCellListEntry auxiliary before) := by
    refine ⟨post.code,heap,(congrFun post.segments .cs).trans resources.cs,
      (congrFun post.segments .ss).trans resources.ss,post.direction.trans resources.direction,
      bx.trans resources.bx,contextRep,?_,?_,?_⟩
    · rw [post.registers .sp (by decide)]
      exact resources.lower
    · rw [post.registers .sp (by decide)]
      exact resources.upper
    · intro offset name lookup
      have original := resources.symbols offset name lookup
      refine ⟨?_,?_⟩
      · apply symbolName_frame original.1
        intro i inside
        rw [post.segments,post.memory]
      · rw [post.registers .sp (by decide)]
        exact original.2
  exact ⟨actual.1,actual.2.1,post,next,(post.registers .si (by decide)).trans source,
    post.registers .dx (by decide)⟩

/-- Transport the proved list return across the actual event-free cell
entry. Caller words and reserve are unchanged; AX changed by MOV AL40 remains
outside the preserved-register frame and is not silently normalized. -/
theorem print_cell_list_return {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world after : BiosWorld} (entry : PrintCellEntryPost before middle)
    (list : PrintReturnPost context reserve registers requests middle out world after) :
    PrintReturnPost context reserve registers requests before out world after := by
  have caller : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    unfold loadWord
    rw [entry.registers .sp (by decide),entry.segments,entry.memory]
  refine ⟨list.returned.trans caller,by rw [list.stack,entry.registers .sp (by decide)],list.pair,
    list.context,list.code,list.segments.trans entry.segments,
    list.direction.trans entry.direction,list.interrupt.trans entry.interrupt,list.trap.trans entry.trap,
    (fun reg notAx notDx notSi notSp => (list.registers reg notAx notDx notSi notSp).trans (entry.registers reg notAx)),
    ?_,list.queue,list.teletype⟩
  intro point protection
  have middleProtected : PrintBootProtected reserve middle point := by
    unfold PrintBootProtected
    rw [entry.registers .sp (by decide)]
    exact protection
  exact (list.bytes point middleProtected).trans (congrFun entry.memory point)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_cell_entry_execution
#print axioms SectorLisp.X86.print_cell_entry_resources
#print axioms SectorLisp.X86.print_cell_list_return
