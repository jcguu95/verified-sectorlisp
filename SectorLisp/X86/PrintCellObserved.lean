import SectorLisp.X86.PrintObservedGoals
import SectorLisp.X86.PrintCellEntry
import SectorLisp.X86.PrintAtomBoundedUntil
import SectorLisp.X86.PrintListTailObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual170 cell classification prefix executes TEST/JS/MOV122
with its observed TEST AF. The bounded encoded cell derives branch122 and
marker40/list124, complete original entry post and same remaining trace. -/
theorem print_cell_bounded_until_entry {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {address : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170) (addressBound : address<8192)
    (source : before.regs .si=encodeCell address) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (printCellListEntry auxiliary before) out world after events ∧
      PrintCellEntryPost before (printCellListEntry auxiliary before) ∧
      ArchitectureCore.Steps 3 before (printCellListEntry auxiliary before) ∧
      BiosExecution 3 before (printCellListEntry auxiliary before) world world [] := by
  obtain ⟨auxiliary,pointerCount,pointerCost,pointerTail,pointerCode,pointerFrame⟩ :=
    print_pointer_bounded_until_dispatch code entry bounded excluded observed
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  have high : 32768≤(before.regs .si).toNat := by
    rw [source,encodeCell_toNat addressBound]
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
  obtain ⟨moveAuxiliary,remaining,moveCost,tail⟩ :=
    print_list_until_cpu_head pointerCode .open listIp
      (excluded _ (by simpa only [pointerFrame.registers] using bounded)) pointerTail
  change BiosExecutionUntil halt remaining (printCellListEntry auxiliary before) out world after events at tail
  have execution := print_cell_entry_execution code entry addressBound source auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2,execution.1,execution.2.1⟩

/-- Actual cell170 first-return refinement uses only the all-observed list
IH on its derived124 resources, actual marker40 and preserved DX. The same
remaining first-return trace is retargeted by the proved stack equality;
complete original caller/frame/heap/events are transported back to170. -/
theorem print_cell_observed_goal {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address reserve : Nat} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest}
    (listIH : PrintListObservedGoal context semantic names address (BitVec.ofNat 8 40)
      registers outRegisters requests reserve) :
    PrintObjectObservedGoal context semantic names (.cell address) registers outRegisters requests reserve := by
  intro before world resources entry source bounded initial count out after events observed
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current under stopped
    omega
  have addressBound : address<8192 := Nat.lt_trans bounded resources.heap.capacity
  obtain ⟨auxiliary,remaining,cost,tail,entryPost,prefixCpu,prefixBios⟩ :=
    print_cell_bounded_until_entry resources.code entry addressBound source (Nat.le_refl _) excluded observed
  have prepared := print_cell_entry_resources resources entry bounded source auxiliary world
  have sameDx := prepared.2.2.2.2.2.trans (congrArg PrintRegisters.dx initial)
  have listObserved : BiosExecutionUntil
      (fun current => ((printCellListEntry auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printCellListEntry auxiliary before) out world after events := by
    simpa only [entryPost.registers .sp (by decide)] using tail
  obtain ⟨post,eventSound,heap,childCpu,childBios⟩ :=
    listIH (printCellListEntry auxiliary before) world prepared.2.2.2.1 entryPost.entry
      prepared.2.2.2.2.1 bounded entryPost.marker sameDx remaining out after events listObserved
  exact ⟨print_cell_list_return entryPost post,eventSound,heap,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_cell_bounded_until_entry
#print axioms SectorLisp.X86.print_cell_observed_goal
