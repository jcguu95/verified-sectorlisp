import SectorLisp.X86.PrintDottedAtom
import SectorLisp.X86.PrintDottedCharacterObserved
import SectorLisp.X86.PrintAtomObservedFirstReturn

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- From ONE actual140 outer first-return trace, extract its real dotted
separator and the actual170 atom first return using the saved145 word.
The name and child resources are derived from the original byte/stack frame;
all original dotted-atom post fields, actual events/count/world and the same
remaining145 trace follow without a selected atom endpoint or count premise. -/
theorem print_dotted_atom_observed_segment (environment : PrintFirmwareAssumptions)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {events : List BiosEvent} {heap : Heap} {next offset : Nat} {name : List Byte}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt totalCount before finalOut world finalAfter events) :
    ∃ (firstCount remaining : Nat) (atomOut : State) (atomWorld : BiosWorld)
      (atomPrefixEvents tailEvents : List BiosEvent),
      totalCount=firstCount+remaining ∧ events=atomPrefixEvents++tailEvents ∧
      atomPrefixEvents=(characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype ∧
      BiosExecutionUntil halt remaining atomOut finalOut atomWorld finalAfter tailEvents ∧
      ArchitectureCore.Steps firstCount before atomOut ∧
      BiosExecution firstCount before atomOut world atomWorld atomPrefixEvents ∧
      PrintDottedAtomPost context name before atomOut world atomWorld ∧ MachineHeap atomOut heap next := by
  obtain ⟨characterCount,afterCharacterCount,middle,between,characterEvents,afterCharacterEvents,
    characterCost,characterPartition,characterEventsSound,afterCharacter,characterCpu,characterBios,
    character,middleHeap⟩ :=
    print_dotted_character_observed_segment environment heapRep code entry cs ss lower upper rep
      bounded excluded observed
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have middleLower : 520≤(middle.regs .sp).toNat := by
    rw [character.stack,decrement]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [character.stack,decrement]
    omega
  have middleSeparate : offset+name.length<(middle.regs .sp).toNat-8 := by
    rw [character.stack,decrement]
    omega
  have middleName := print_dotted_character_name represented heapRep.ds character separate
  have middleSource : middle.regs .si=BitVec.ofNat 16 offset := character.source.trans source
  have middleBound : (middle.regs .sp).toNat≤ceiling := by
    rw [character.stack,decrement]
    omega
  have atomEndpoint : (middle.regs .sp).toNat<(finalOut.regs .sp).toNat := by
    have stopped := bios_until_stopped afterCharacter
    have beyond : ceiling<(finalOut.regs .sp).toNat := by
      by_cases within : (finalOut.regs .sp).toNat≤ceiling
      · exact False.elim (excluded finalOut within stopped)
      · omega
    omega
  obtain ⟨atomCount,remaining,atomOut,atomWorld,atomEvents,tailEvents,
    atomCost,atomPartition,atomRun,atomGuarded,remainder⟩ := bios_until_first_cut
      (cut := fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      afterCharacter atomEndpoint
  obtain ⟨atom,atomEventsSound,atomCpu,atomBios⟩ :=
    print_atom_observed_first_return environment character.code character.entry
      ((congrFun character.segments .cs).trans cs) middleHeap.ds
      ((congrFun character.segments .ss).trans ss) (character.direction.trans direction)
      middleLower middleUpper character.context middleName middleSource middleSeparate atomRun
  have run : BiosExecution (characterCount+atomCount) before atomOut world atomWorld
      (characterEvents++atomEvents) := bios_execution_append characterBios atomBios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → atomOut.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (atom.registers reg notAx notDx notSi notSp).trans
      (character.registers reg notAx notDx notSp)
  have result : PrintDottedAtomPost context name before atomOut world atomWorld :=
    ⟨atom.returned.trans character.savedReturn,
      by rw [atom.stack,character.stack]; exact stackCancel,
      by rw [atom.source,character.source],by rw [atom.pair,character.pair],
      atom.context,atom.code,atom.segments.trans character.segments,
      atom.direction.trans character.direction,atom.interrupt.trans character.interrupt,
      atom.trap.trans character.trap,frame,
      fun point protection => print_dotted_atom_bytes lower character atom protection,
      atom.queue.trans character.queue,
      by rw [atom.teletype,character.teletype,List.append_assoc]⟩
  have eventsSound : characterEvents++atomEvents=
      (characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype := by
    rw [characterEventsSound,atomEventsSound,List.map_append]
  refine ⟨characterCount+atomCount,remaining,atomOut,atomWorld,characterEvents++atomEvents,tailEvents,
    by omega,?_,eventsSound,remainder,bios_execution_steps run,run,result,
    print_name_heap middleHeap atom middleUpper⟩
  rw [characterPartition,atomPartition,List.append_assoc]

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_atom_observed_segment
