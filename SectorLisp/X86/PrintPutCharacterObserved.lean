import SectorLisp.X86.PrintPutCharacter
import SectorLisp.X86.PrintCharacterFirstReturn
import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.BiosExecutionUntilCut

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

/-- From ONE complete observed outer trace at167, extract the actual CALL
and first PutChar return for any SI object. An initial stack ceiling and the
outer halt exclusion imply the inner endpoint; no represented atom name or
successful child result is needed. The full original separator post, actual
event/count/world partition and same remaining outer trace are derived. -/
theorem print_put_character_observed_segment {halt : State → Prop} {ceiling count : Nat}
    {context : PrintContext} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (environment : PrintFirmwareAssumptions)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ (characterCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      count=1+characterCount+remaining ∧ events=characterEvents++tailEvents ∧
      BiosExecutionUntil (fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
        characterCount (printAtomCall before) stopped world next characterEvents ∧
      BiosExecutionPrefix halt characterCount (printAtomCall before) stopped world next characterEvents ∧
      BiosExecutionUntil halt remaining stopped out next after tailEvents ∧
      characterEvents=(characterRequests context (readByteReg before .al)).map BiosEvent.teletype ∧
      PrintPutCharacterPost context before stopped world next ∧
      ArchitectureCore.Steps (1+characterCount) before stopped ∧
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
  have callRun := print_atom_site_execution code .call entry false world
  have calledStep : FullCore.step before=some (printAtomCall before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 0xffeb))) (length := 3)
      code 167 3 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨afterCallCount,callCost,afterCall⟩ := bios_until_full_cpu_head calledStep (excluded before bounded) observed
  have endpoint : ((printAtomCall before).regs .sp).toNat<(out.regs .sp).toNat := by
    have stopped := bios_until_stopped afterCall
    have beyond : ceiling<(out.regs .sp).toNat := by
      by_cases within : (out.regs .sp).toNat≤ceiling
      · exact False.elim (excluded out within stopped)
      · omega
    rw [registers.1,decrement]
    omega
  obtain ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,cutCost,eventPartition,
    characterRun,guarded,tail⟩ := bios_until_first_cut
      (cut := fun current => ((printAtomCall before).regs .sp).toNat<(current.regs .sp).toNat)
      afterCall endpoint
  obtain ⟨firmware,characterCost,eventSound,charPost,cpu,bios,observation⟩ :=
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
  have pair : printRegistersOf stopped=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    rw [charPost.pair,sameAl]
    unfold putCharacter printRegistersOf
    rw [registers.2.1 .dx (by decide)]
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : stopped.regs .sp=before.regs .sp := by
    rw [charPost.stack,registers.1]
    exact stackCancel
  have output : next.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [charPost.teletype,sameAl]
  have outRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → stopped.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (registers.2.1 reg notSp)
  have bytes : ∀ point, PrintNameBootProtected before point → stopped.memory point=before.memory point := by
    intro point protection
    exact print_call_character_byte_frame entry ss lower upper charPost protection
  have post : PrintPutCharacterPost context before stopped world next :=
    ⟨charPost.returned.trans (print_atom_call_return_word entry),stack,pair,charPost.context,charPost.code,
      charPost.segments.trans registers.2.2.1,
      charPost.direction.trans (congrArg (fun f => f.direction) registers.2.2.2),
      charPost.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2),
      charPost.trap.trans (congrArg (fun f => f.trap) registers.2.2.2),
      outRegisters,bytes,charPost.queue,output⟩
  refine ⟨characterCount,remaining,stopped,next,characterEvents,tailEvents,by omega,eventPartition,
    characterRun,guarded,tail,requestEvents,post,bios_execution_steps whole,whole,?_⟩
  intro caller above bound
  exact (print_character_caller_word charPost calledLayout (by rw [registers.1,decrement]; omega) bound).trans
    (print_atom_call_caller_word entry ss (by omega) upper above bound)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_put_character_observed_segment
