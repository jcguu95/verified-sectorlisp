import SectorLisp.X86.PrintDottedCharacter
import SectorLisp.X86.PrintListTailObserved
import SectorLisp.X86.PrintPutCharacterObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem dotted_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- The same actual140 outer trace executes MOV249/CALL142. Initial
resources derive167, saved145, SI preservation and heap/code; no selected
dotted atom output, callee result or branch target is assumed. -/
theorem print_dotted_bounded_until_prelude {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {heap : Heap} {next : Nat}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (printDottedCall before) out world after events ∧
      RuntimeCodeLoaded (printDottedCall before) ∧ MachineHeap (printDottedCall before) heap next ∧
      (printDottedCall before).ip=167 ∧ (printDottedCall before).regs .si=before.regs .si ∧
      readByteReg (printDottedCall before) .al=BitVec.ofNat 8 249 ∧
      loadWord (printDottedCall before) .ss ((printDottedCall before).regs .sp)=145 ∧
      ArchitectureCore.Steps 2 before (printDottedCall before) ∧
      BiosExecution 2 before (printDottedCall before) world world [] := by
  obtain ⟨moveAuxiliary,moveCount,moveCost,moveTail⟩ :=
    print_list_until_cpu_head code .dot entry (excluded before bounded) observed
  change BiosExecutionUntil halt moveCount (printDottedMove before) out world after events at moveTail
  have moveCode : RuntimeCodeLoaded (printDottedMove before) := code
  have moveIp : (printDottedMove before).ip=142 := by
    change before.ip+2=142
    rw [entry]
    rfl
  have moveSp : (printDottedMove before).regs .sp=before.regs .sp := rfl
  obtain ⟨callAuxiliary,remaining,callCost,tail⟩ :=
    print_list_until_cpu_head moveCode .callTail moveIp
      (excluded _ (by simpa only [moveSp] using bounded)) moveTail
  change BiosExecutionUntil halt remaining (printDottedCall before) out world after events at tail
  have prelude := print_dotted_prelude_execution heapRep code entry cs ss lower upper world
  exact ⟨remaining,by omega,tail,prelude.2.2.1,prelude.2.2.2.1,
    prelude.2.2.2.2.1,prelude.2.2.2.2.2.1,prelude.2.2.2.2.2.2.1,
    prelude.2.2.2.2.2.2.2,prelude.1,prelude.2.1⟩

/-- Extract the actual dotted separator segment from ONE outer first-return
trace: real MOV249/CALL142/CALL167/PutChar/firmware/RET. The original complete
dotted-character post, saved145, heap, actual counts/world/events and same
remaining170 trace follow without a supplied name or successful atom result. -/
theorem print_dotted_character_observed_segment (environment : PrintFirmwareAssumptions)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {events : List BiosEvent} {heap : Heap} {nextAddress : Nat}
    (heapRep : MachineHeap before heap nextAddress) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt totalCount before finalOut world finalAfter events) :
    ∃ (firstCount remaining : Nat) (middle : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      totalCount=firstCount+remaining ∧ events=characterEvents++tailEvents ∧
      characterEvents=(characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype ∧
      BiosExecutionUntil halt remaining middle finalOut next finalAfter tailEvents ∧
      ArchitectureCore.Steps firstCount before middle ∧
      BiosExecution firstCount before middle world next characterEvents ∧
      PrintDottedCharacterPost context before middle world next ∧ MachineHeap middle heap nextAddress := by
  obtain ⟨afterPreludeCount,preludeCost,afterPrelude,callCode,callHeap,callEntry,callSource,
    callCharacter,callReturn,preludeCpu,preludeBios⟩ :=
    print_dotted_bounded_until_prelude heapRep code entry cs ss (by omega) upper bounded excluded observed
  have registers := print_dotted_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLower : 520≤((printDottedCall before).regs .sp).toNat := by
    rw [registers.1,decrement]
    omega
  have calledUpper : ((printDottedCall before).regs .sp).toNat+1<32768 := by
    rw [registers.1,decrement]
    omega
  have calledBound : ((printDottedCall before).regs .sp).toNat≤ceiling := by
    rw [registers.1,decrement]
    omega
  have calledContext := dotted_context rep (registers.2.2.1 .bx (by decide) (by decide))
  obtain ⟨characterCount,remaining,middle,next,characterEvents,tailEvents,
    characterCost,eventPartition,characterRun,characterGuarded,remainder,eventSound,
    post,characterCpu,characterBios,callerWords⟩ :=
    print_put_character_observed_segment callCode callEntry cs ss calledLower calledUpper
      calledContext environment calledBound excluded afterPrelude
  have run : BiosExecution (2+(1+characterCount)) before middle world next characterEvents := by
    simpa only [List.nil_append] using bios_execution_append preludeBios characterBios
  have pair : printRegistersOf middle=putCharacter (printRegistersOf before) (BitVec.ofNat 8 249) := by
    rw [post.pair,print_dotted_character]
    unfold putCharacter printRegistersOf
    rw [registers.2.2.1 .dx (by decide) (by decide)]
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → middle.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (post.registers reg notAx notDx notSp).trans (registers.2.2.1 reg notAx notSp)
  have result : PrintDottedCharacterPost context before middle world next :=
    ⟨post.entry,post.stack.trans registers.1,frame .si (by decide) (by decide) (by decide),
      print_dotted_character_return_word entry ss lower upper post,pair,post.context,post.code,
      post.segments.trans registers.2.2.2.1,
      post.direction.trans (congrArg (fun f => f.direction) registers.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) registers.2.2.2.2),frame,
      fun point protection => print_dotted_character_bytes entry ss lower upper post protection,
      post.queue,by rw [post.teletype,print_dotted_character]⟩
  have eventsSound : characterEvents=
      (characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype := by
    simpa only [print_dotted_character] using eventSound
  exact ⟨2+(1+characterCount),remaining,middle,next,characterEvents,tailEvents,by omega,eventPartition,
    eventsSound,remainder,bios_execution_steps run,run,result,print_put_character_heap callHeap post calledUpper⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_bounded_until_prelude
#print axioms SectorLisp.X86.print_dotted_character_observed_segment
