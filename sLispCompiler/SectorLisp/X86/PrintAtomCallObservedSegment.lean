import SectorLisp.X86.PrintAtomCallFrames
import SectorLisp.X86.PrintCharacterFirstReturn
import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.BiosExecutionUntilCut

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

/-- From one complete actual printer caller-return path at167, extract its
real CALL and first PutChar return segment, retaining the same outer-guarded
prefix, remaining trace, actual counts/world/events and name/caller frame.
The innerSP endpoint follows the original observed outerSP stop and CALL-2;
the actual character theorem then derives170/SP/name and semantic requests.
No child segmentation, successful printer post, selected firmware or count
matching premise is supplied. Name-byte resources and BIOS ABI are initial. -/
theorem print_atom_call_observed_segment {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (environment : PrintFirmwareAssumptions)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (characterCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      count=1+characterCount+remaining ∧ events=characterEvents++tailEvents ∧
      BiosExecutionUntil (fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining stopped out next after tailEvents ∧
      characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype ∧
      stopped.ip=170 ∧ stopped.regs .sp=before.regs .sp ∧ SymbolName stopped offset name ∧
      PrintCharacterPost context (printAtomCall before) stopped world next ∧
      BiosExecution (1+characterCount) before stopped world next characterEvents ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord stopped .ss caller=loadWord before .ss caller) := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext : PrintContextRep context (printAtomCall before) := by
    constructor
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/256)=context.page
      rw [registers.2.1 .bx (by decide)]
      exact rep.page
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/1)=context.color
      rw [registers.2.1 .bx (by decide)]
      exact rep.color
  have calledName := print_atom_call_name represented entry ds ss (by omega) upper (by omega)
  have callRun := print_atom_site_execution code .call entry false world
  have calledStep : FullCore.step before=some (printAtomCall before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 0xffeb))) (length := 3)
      code 167 3 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨afterCallCount,callCost,afterCall⟩ := bios_until_full_cpu_head calledStep (by omega) observed
  have endpoint : ((printAtomCall before).regs .sp).toNat<(out.regs .sp).toNat := by
    have stopped := bios_until_stopped afterCall
    rw [registers.1,decrement]
    omega
  obtain ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,cutCost,eventPartition,
    characterRun,guarded,tail⟩ := bios_until_first_cut
      (cut := fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
      afterCall endpoint
  obtain ⟨firmware,characterCost,eventSound,post,cpu,bios,observation⟩ :=
    print_character_observed_first_return environment calledCode calledIp calledLayout cs calledContext characterRun
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [registers.2.1 .ax (by decide)]
  have requestEvents : characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype := by
    simpa only [sameAl] using eventSound
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] := callRun.2
  have whole : BiosExecution (1+characterCount) before stopped world next characterEvents := by
    simpa only [List.nil_append] using bios_execution_append callBios bios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stoppedStack : stopped.regs .sp=before.regs .sp := by
    rw [post.stack,registers.1]
    exact stackCancel
  have stoppedName : SymbolName stopped offset name :=
    print_character_name calledName ds post (by rw [registers.1,decrement]; omega)
  refine ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,by omega,eventPartition,
    characterRun,guarded,tail,requestEvents,post.returned.trans (print_atom_call_return_word entry),
    stoppedStack,stoppedName,post,whole,?_⟩
  intro caller above bound
  exact (print_character_caller_word post calledLayout (by rw [registers.1,decrement]; omega) bound).trans
    (print_atom_call_caller_word entry ss (by omega) upper above bound)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_call_observed_segment
