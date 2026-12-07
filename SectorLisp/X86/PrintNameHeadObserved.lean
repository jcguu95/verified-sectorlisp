import SectorLisp.X86.PrintNameHead
import SectorLisp.X86.PrintAtomBoundedUntil
import SectorLisp.X86.PrintAtomCallObservedSegment

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private theorem name_head_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- From ONE actual174 complete name-return run with a represented nonzero
byte, extract LODSB/TEST/JNE, actualCALL/PutChar/firmware/RET and TESTSI/JS.
Both logical AF choices come from this run. The same remaining outer-SP trace,
event/count/world partition and reusable head/name/source/caller frames are
derived, not supplied as a successful recursive machine result. -/
theorem print_name_head_observed_segment {context : PrintContext} {before finalOut : State} {world finalAfter : BiosWorld}
    {totalCount : Nat} {events : List BiosEvent}
    {offset : Nat} {byte : Byte} {rest : List Byte}
    (environment : PrintFirmwareAssumptions) (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (name : SymbolName before offset (byte::rest))
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+(byte::rest).length<(before.regs .sp).toNat-8)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      totalCount before finalOut world finalAfter events) :
    ∃ (characterCount remaining : Nat) (middle : State) (next : BiosWorld)
      (characterEvents tailEvents : List BiosEvent),
      totalCount=characterCount+6+remaining ∧ events=characterEvents++tailEvents ∧
      characterEvents=(characterRequests context byte).map BiosEvent.teletype ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle finalOut next finalAfter tailEvents ∧
      ArchitectureCore.Steps (characterCount+6) before middle ∧
      BiosExecution (characterCount+6) before middle world next characterEvents ∧
      PrintNameHeadPost context before middle byte ∧ SymbolName middle offset (byte::rest) ∧
      SymbolName middle (offset+1) rest ∧ middle.regs .si=BitVec.ofNat 16 (offset+1) ∧
      next.keys=world.keys ∧ next.teletype=world.teletype++characterRequests context byte := by
  have head := print_symbol_name_head name source
  have nonzero : byte ≠ 0 := name.nonzero byte (by simp)
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨byteAuxiliary,byteCount,byteCost,byteTail,bytePost⟩ :=
    print_atom_bounded_until_byte code entry direction (Nat.le_refl _) excluded observed
  have bytes := print_atom_byte_execution code entry direction byteAuxiliary world
  have byteEntry : (printAtomByte byteAuxiliary before).ip=167 := by
    rw [bytePost.entry,head,if_neg nonzero]
  have byteStack : (printAtomByte byteAuxiliary before).regs .sp=before.regs .sp :=
    bytePost.registers .sp (by decide) (by decide)
  have byteCS : (printAtomByte byteAuxiliary before).segments .cs=0x7c0 :=
    (congrFun bytePost.segments .cs).trans cs
  have byteDS : (printAtomByte byteAuxiliary before).segments .ds=0x7c0 :=
    (congrFun bytePost.segments .ds).trans ds
  have byteSS : (printAtomByte byteAuxiliary before).segments .ss=0x7c0 :=
    (congrFun bytePost.segments .ss).trans ss
  have byteContext := name_head_context rep (bytePost.registers .bx (by decide) (by decide))
  have byteName := print_byte_name name bytePost
  have callTail : BiosExecutionUntil
      (fun current => ((printAtomByte byteAuxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      byteCount (printAtomByte byteAuxiliary before) finalOut world finalAfter events := by
    simpa only [byteStack] using byteTail
  obtain ⟨count,afterCallCount,callOut,after,characterEvents,tailEvents,callCost,eventPartition,
    characterRun,characterGuarded,afterCharacter,callEvents,returnIp,returnStack,callName,charPost,callBios,caller⟩ :=
    print_atom_call_observed_segment bytePost.code byteEntry byteCS byteDS byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper)
      byteContext byteName (by rw [byteStack]; exact separate) environment callTail
  have callRegisters := print_atom_call_registers (printAtomByte byteAuxiliary before)
  have callSource : callOut.regs .si=before.regs .si+1 :=
    ((charPost.registers .si (by decide) (by decide) (by decide)).trans
      (callRegisters.2.1 .si (by decide))).trans bytePost.source
  have callSourceWord : callOut.regs .si=BitVec.ofNat 16 (offset+1) := by
    rw [callSource,source]
    change BitVec.ofNat 16 offset+BitVec.ofNat 16 1=BitVec.ofNat 16 (offset+1)
    rw [BitVec.ofNat_add_ofNat]
  have sourceBound : (callOut.regs .si).toNat<32768 := by
    rw [callSourceWord]
    simp only [BitVec.toNat_ofNat]
    have bound := name.bound
    simp only [List.length_cons] at bound
    omega
  have callerTail : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      afterCallCount callOut finalOut after finalAfter tailEvents := by
    simpa only [byteStack] using afterCharacter
  have callStack : callOut.regs .sp=before.regs .sp := returnStack.trans byteStack
  obtain ⟨pointerAuxiliary,remaining,pointerCost,tail,pointerCode,pointerFrame⟩ :=
    print_pointer_bounded_until_dispatch charPost.code returnIp
      (by simpa only [callStack] using Nat.le_refl (before.regs .sp).toNat) excluded callerTail
  have pointer := print_pointer_dispatch_execution charPost.code returnIp pointerAuxiliary after
  have frame := pointer.2.2
  have nextIp := print_pointer_dispatch_ip pointerAuxiliary returnIp sourceBound
  have calledAl : readByteReg (printAtomCall (printAtomByte byteAuxiliary before)) .al=byte := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [callRegisters.2.1 .ax (by decide)]
    exact bytePost.character.trans head
  have pairCall : printRegistersOf callOut=putCharacter (printRegistersOf before) byte := by
    rw [charPost.pair,calledAl]
    unfold putCharacter printRegistersOf
    rw [callRegisters.2.1 .dx (by decide),bytePost.registers .dx (by decide) (by decide)]
  have pairNext : printRegistersOf (printPointerDispatch pointerAuxiliary callOut)=
      putCharacter (printRegistersOf before) byte := by
    unfold printRegistersOf
    rw [frame.registers]
    exact pairCall
  have sameByteAl : readByteReg (printAtomByte byteAuxiliary before) .al=byte := bytePost.character.trans head
  have callRun : BiosExecution (1+count) (printAtomByte byteAuxiliary before) callOut world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [callEvents,sameByteAl] using callBios
  have run : BiosExecution (count+6) before (printPointerDispatch pointerAuxiliary callOut) world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append,List.append_nil] using
      bios_execution_append bytes.2.1 (bios_execution_append callRun pointer.1)
  have nextStack : (printPointerDispatch pointerAuxiliary callOut).regs .sp=before.regs .sp :=
    ((congrFun frame.registers .sp).trans returnStack).trans byteStack
  have nextSource : (printPointerDispatch pointerAuxiliary callOut).regs .si=before.regs .si+1 :=
    (congrFun frame.registers .si).trans callSource
  have nextSegments : (printPointerDispatch pointerAuxiliary callOut).segments=before.segments :=
    ((frame.segments.trans charPost.segments).trans callRegisters.2.2.1).trans bytePost.segments
  have nextDirection : (printPointerDispatch pointerAuxiliary callOut).flags.direction=before.flags.direction :=
    ((frame.direction.trans charPost.direction).trans
      (congrArg (fun f => f.direction) callRegisters.2.2.2)).trans bytePost.direction
  have nextInterrupt : (printPointerDispatch pointerAuxiliary callOut).flags.interrupt=before.flags.interrupt :=
    ((frame.interrupt.trans charPost.interrupt).trans
      (congrArg (fun f => f.interrupt) callRegisters.2.2.2)).trans bytePost.interrupt
  have nextTrap : (printPointerDispatch pointerAuxiliary callOut).flags.trap=before.flags.trap :=
    ((frame.trap.trans charPost.trap).trans
      (congrArg (fun f => f.trap) callRegisters.2.2.2)).trans bytePost.trap
  have nextRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp →
      (printPointerDispatch pointerAuxiliary callOut).regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (((congrFun frame.registers reg).trans (charPost.registers reg notAx notDx notSp)).trans
      (callRegisters.2.1 reg notSp)).trans (bytePost.registers reg notAx notSi)
  have nextBytes : ∀ point, PrintNameBootProtected before point →
      (printPointerDispatch pointerAuxiliary callOut).memory point=before.memory point := by
    intro point protection
    rw [frame.memory]
    have shifted : PrintNameBootProtected (printAtomByte byteAuxiliary before) point :=
      print_name_protection_transport byteStack protection
    exact (print_call_character_byte_frame byteEntry byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper) charPost shifted).trans
      (congrFun bytePost.memory point)
  have nextContext : PrintContextRep context (printPointerDispatch pointerAuxiliary callOut) :=
    name_head_context rep (nextRegisters .bx (by decide) (by decide) (by decide) (by decide))
  have post : PrintNameHeadPost context before (printPointerDispatch pointerAuxiliary callOut) byte :=
    ⟨nextIp,pointer.2.1,nextStack,nextSource,pairNext,nextContext,nextSegments,
      nextDirection,nextInterrupt,nextTrap,nextRegisters,nextBytes⟩
  have nextName := print_control_name callName frame
  have nextSourceWord : (printPointerDispatch pointerAuxiliary callOut).regs .si=BitVec.ofNat 16 (offset+1) :=
    (congrFun frame.registers .si).trans callSourceWord
  have output : after.teletype=world.teletype++characterRequests context byte := by
    rw [charPost.teletype,calledAl]
  have eventSound : characterEvents=(characterRequests context byte).map BiosEvent.teletype := by
    simpa only [sameByteAl] using callEvents
  have actualHead : BiosExecution (count+6) before (printPointerDispatch pointerAuxiliary callOut)
      world after characterEvents := by
    rw [eventSound]
    exact run
  exact ⟨count,remaining,printPointerDispatch pointerAuxiliary callOut,after,characterEvents,tailEvents,
    by omega,eventPartition,eventSound,tail,bios_execution_steps actualHead,actualHead,
    post,nextName,print_symbol_name_tail nextName,nextSourceWord,charPost.queue,output⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_head_observed_segment
