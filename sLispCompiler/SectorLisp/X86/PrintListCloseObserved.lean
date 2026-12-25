import SectorLisp.X86.PrintListClose
import SectorLisp.X86.PrintListTailObserved
import SectorLisp.X86.PrintCharacterFirstReturn

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private theorem close_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Invert the actual MOV145/XOR147 prefix with its observed XOR AF.
The same outer first-stop trace reaches149 with the derived closing byte41
and the complete original prefix frame; no selected byte or callee output. -/
theorem print_list_bounded_until_close_prefix {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (printListClosePrefix auxiliary before) out world after events ∧
      PrintListClosePrefixPost before (printListClosePrefix auxiliary before) ∧
      ArchitectureCore.Steps 2 before (printListClosePrefix auxiliary before) ∧
      BiosExecution 2 before (printListClosePrefix auxiliary before) world world [] := by
  obtain ⟨moveAuxiliary,moveCount,moveCost,moveTail⟩ :=
    print_list_until_cpu_head code .close entry (excluded before bounded) observed
  change BiosExecutionUntil halt moveCount (printListCloseMove before) out world after events at moveTail
  have moveCode : RuntimeCodeLoaded (printListCloseMove before) := code
  have moveIp : (printListCloseMove before).ip=147 := by
    change before.ip+2=147
    rw [entry]
    rfl
  have moveSp : (printListCloseMove before).regs .sp=before.regs .sp := rfl
  obtain ⟨auxiliary,remaining,xorCost,tail⟩ :=
    print_list_until_cpu_head moveCode .closeXor moveIp
      (excluded _ (by simpa only [moveSp] using bounded)) moveTail
  change BiosExecutionUntil halt remaining (printListClosePrefix auxiliary before) out world after events at tail
  have execution := print_list_close_prefix_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2,execution.1,execution.2.1⟩

/-- Every actual145 first-SP-return derives the real closing instructions,
then the same actual149 PutChar/firmware/RET. The complete original close
post, raw register semantics, caller and semantic event order are derived
for the actual endpoint/world with explicit firmware preservation only. -/
theorem print_list_close_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintListClosePost context before out world after ∧
    events=(characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,characterCount,prefixCost,tail,closeFrame,prefixCpu,prefixBios⟩ :=
    print_list_bounded_until_close_prefix code entry (Nat.le_refl _) excluded observed
  have prefixStack : (printListClosePrefix auxiliary before).regs .sp=before.regs .sp :=
    closeFrame.registers .sp (by decide)
  have prefixCS : (printListClosePrefix auxiliary before).segments .cs=0x7c0 :=
    (congrFun closeFrame.segments .cs).trans cs
  have prefixSS : (printListClosePrefix auxiliary before).segments .ss=0x7c0 :=
    (congrFun closeFrame.segments .ss).trans ss
  have layout : InterruptLayout (printListClosePrefix auxiliary before) :=
    ⟨prefixSS,by rw [prefixStack]; exact lower,by rw [prefixStack]; exact upper⟩
  have prefixContext := close_context rep (closeFrame.registers .bx (by decide))
  have characterRun : BiosExecutionUntil
      (fun current => ((printListClosePrefix auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      characterCount (printListClosePrefix auxiliary before) out world after events := by
    simpa only [prefixStack] using tail
  obtain ⟨firmware,characterCost,eventSound,charPost,charCpu,charBios,observation⟩ :=
    print_character_observed_first_return environment closeFrame.code closeFrame.entry layout prefixCS prefixContext characterRun
  have returned : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [charPost.returned]
    unfold loadWord
    rw [closeFrame.memory,closeFrame.segments,prefixStack]
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [charPost.stack,prefixStack]
  have pair : printRegistersOf out=
      putCharacter (printRegistersOf before) (BitVec.ofNat 8 41) := by
    rw [charPost.pair,closeFrame.character]
    unfold putCharacter printRegistersOf
    rw [closeFrame.registers .dx (by decide)]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (closeFrame.registers reg notAx)
  have bytes : ∀ point, PutCharBootProtected before point →
      out.memory point=before.memory point := by
    intro point protection
    have shifted : PutCharBootProtected (printListClosePrefix auxiliary before) point := by
      unfold PutCharBootProtected
      rw [prefixStack]
      exact protection
    exact (charPost.bytes point shifted).trans (congrFun closeFrame.memory point)
  have output : after.teletype=world.teletype++characterRequests context (BitVec.ofNat 8 41) := by
    rw [charPost.teletype,closeFrame.character]
  have post : PrintListClosePost context before out world after :=
    ⟨returned,stack,pair,charPost.context,charPost.code,charPost.segments.trans closeFrame.segments,registers,
      charPost.direction.trans closeFrame.direction,charPost.interrupt.trans closeFrame.interrupt,
      charPost.trap.trans closeFrame.trap,bytes,charPost.queue,output⟩
  have eventsSound : events=(characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype := by
    simpa only [closeFrame.character] using eventSound
  exact ⟨post,eventsSound,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_bounded_until_close_prefix
#print axioms SectorLisp.X86.print_list_close_observed_first_return
