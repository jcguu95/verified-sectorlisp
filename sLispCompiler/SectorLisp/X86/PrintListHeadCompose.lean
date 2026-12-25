import SectorLisp.X86.PrintListHeadSavedFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

structure PrintListHeadPost (printContext : PrintContext) (reserve : Nat)
    (outRegisters : PrintRegisters) (requests : List TeletypeRequest) (tail : Word)
    (before out : State) (world after : BiosWorld) : Prop where
  entry : out.ip=131
  stack : out.regs .sp=before.regs .sp-2
  savedTail : loadWord out .ss (before.regs .sp-2)=tail
  pair : printRegistersOf out=outRegisters
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintBootProtected (reserve+4) before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++
    (characterRequests printContext (readByteReg before .al)++requests)

/-- Composition of actual executions, not a recursive termination premise:
PUSH124/MOV126/CALL128 are proved here from fixed bytes. The supplied prefix
and child BIOS runs must be actual runs at their precise states, accompanied
by their proved posts. A later semantic induction provides those child runs.
The CAR input, saved encoded CDR and131 continuation are all derived. -/
theorem print_list_head_execution_compose {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world between after : BiosWorld} {heap : Heap} {next address : Nat} {car cdr : Ptr}
    {prefixCount childCount : Nat} (heapRep : MachineHeap before heap next)
    (cell : heap address=some (car,cdr)) (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2) (budget : 8≤reserve)
    (prefixRun : BiosExecution prefixCount (printListHeadCall before) middle world between
      ((characterRequests context (readByteReg (printListHeadCall before) .al)).map BiosEvent.teletype))
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    (childRun : BiosExecution childCount middle out between after (requests.map BiosEvent.teletype))
    (child : PrintReturnPost context reserve registers requests middle out between after) :
    ArchitectureCore.Steps ((3+prefixCount)+childCount) before out ∧
    BiosExecution ((3+prefixCount)+childCount) before out world after
      ((characterRequests context (readByteReg before .al)++requests).map BiosEvent.teletype) ∧
    PrintListHeadPost context reserve registers requests (encodePtr cdr) before out world after ∧
    MachineHeap out heap next ∧ middle.regs .si=encodePtr car := by
  have prelude := print_list_head_prelude_execution heapRep cell code entry cs ss
    (by omega) upper source bx world
  have headRegisters := print_list_head_registers before
  have sameAl : readByteReg (printListHeadCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printListHeadCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [headRegisters.2.2.1 .ax (by decide) (by decide)]
  have prefixBios : BiosExecution (3+prefixCount) before middle world between
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using bios_execution_append prelude.2.1 prefixRun
  have run : BiosExecution ((3+prefixCount)+childCount) before out world after
      ((characterRequests context (readByteReg before .al)++requests).map BiosEvent.teletype) := by
    simpa only [List.map_append] using bios_execution_append prefixBios childRun
  have returned := print_list_head_child_return entry ss lower upper separator child
  have saved : loadWord out .ss (before.regs .sp-2)=encodePtr cdr := by
    rw [print_list_head_child_saved_tail entry ss lower upper separator child,bx,source,
      show (2 : Word)+encodeCell address=encodeCell address+2 from BitVec.add_comm _ _]
    exact (heapRep.encoded address car cdr cell).2
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (child.registers reg notAx notDx notSi notSp).trans
      ((separator.registers reg notAx notDx notSp).trans (headRegisters.2.2.1 reg notSi notSp))
  have post : PrintListHeadPost context reserve registers requests (encodePtr cdr) before out world after :=
    ⟨returned.1,returned.2,saved,child.pair,child.context,child.code,
      child.segments.trans (separator.segments.trans headRegisters.2.2.2.1),
      child.direction.trans (separator.direction.trans (congrArg (fun f => f.direction) headRegisters.2.2.2.2)),
      child.interrupt.trans (separator.interrupt.trans (congrArg (fun f => f.interrupt) headRegisters.2.2.2.2)),
      child.trap.trans (separator.trap.trans (congrArg (fun f => f.trap) headRegisters.2.2.2.2)),frame,
      fun point protection => print_list_head_child_bytes entry ss lower upper budget separator child protection,
      child.queue.trans separator.queue,
      by rw [child.teletype,separator.teletype,sameAl,List.append_assoc]⟩
  have firstOffset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondOffset : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [headRegisters.1,secondOffset,firstOffset]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [separator.stack]
    exact callUpper
  have middleHeap := print_put_character_heap prelude.2.2.2.1 separator callUpper
  have outHeap := print_return_heap middleHeap child middleUpper
  have head : middle.regs .si=encodePtr car :=
    (separator.registers .si (by decide) (by decide) (by decide)).trans prelude.2.2.2.2.2.1
  exact ⟨bios_execution_steps run,run,post,outHeap,head⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_head_execution_compose
