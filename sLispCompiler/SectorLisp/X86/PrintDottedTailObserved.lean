import SectorLisp.X86.PrintDottedTail
import SectorLisp.X86.PrintDottedAtomObserved
import SectorLisp.X86.PrintListCloseObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual140 first-SP-return traverses its actual dotted separator,
atom name/RET145 and remaining closing trace. Full original dotted-tail
caller/SP/SI/raw-register/heap/byte posts and semantic events are derived for
the actual endpoint/world, without selected firmware/output/count premises. -/
theorem print_dotted_tail_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent} {heap : Heap} {next offset : Nat} {name : List Byte}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintDottedTailPost context name before out world after ∧
    events=(dottedTailRequests context name).map BiosEvent.teletype ∧
    MachineHeap out heap next ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨firstCount,closeCount,middle,between,atomEvents,closeEvents,
    atomCost,eventPartition,atomEventsSound,afterAtom,atomCpu,atomBios,atom,middleHeap⟩ :=
    print_dotted_atom_observed_segment environment heapRep code entry cs ss direction lower upper
      rep represented source separate (Nat.le_refl _) excluded observed
  have middleLower : 518≤(middle.regs .sp).toNat := by
    rw [atom.stack]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [atom.stack]
    exact upper
  have closingObserved : BiosExecutionUntil
      (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      closeCount middle out between after closeEvents := by
    simpa only [atom.stack] using afterAtom
  obtain ⟨close,closeEventsSound,closeCpu,closeBios⟩ :=
    print_list_close_observed_first_return environment atom.code atom.entry
      ((congrFun atom.segments .cs).trans cs) ((congrFun atom.segments .ss).trans ss)
      middleLower middleUpper atom.context closingObserved
  have result : PrintDottedTailPost context name before out world after :=
    ⟨close.returned.trans (print_dotted_atom_caller_word atom ss upper),
      by rw [close.stack,atom.stack],
      (close.registers .si (by decide) (by decide) (by decide)).trans atom.source,
      by simpa only [dottedTailRegisters,atom.pair] using close.pair,close.context,close.code,close.segments.trans atom.segments,
      close.direction.trans atom.direction,close.interrupt.trans atom.interrupt,
      close.trap.trans atom.trap,
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans (atom.registers reg notAx notDx notSi notSp),
      fun point protection => print_dotted_tail_bytes atom close protection,
      close.queue.trans atom.queue,
      by simpa only [dottedTailRequests,atom.teletype,List.append_assoc] using close.teletype⟩
  have eventsSound : events=(dottedTailRequests context name).map BiosEvent.teletype := by
    rw [eventPartition,atomEventsSound,closeEventsSound]
    simp only [dottedTailRequests,List.map_append]
  exact ⟨result,eventsSound,print_close_heap middleHeap close middleUpper,
    bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_tail_observed_first_return
