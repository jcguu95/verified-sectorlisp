import SectorLisp.X86.PrintNameFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

structure PrintNameHeadPost (context : PrintContext) (before out : State) (byte : Byte) : Prop where
  entry : out.ip=174
  code : RuntimeCodeLoaded out
  stack : out.regs .sp=before.regs .sp
  source : out.regs .si=before.regs .si+1
  pair : printRegistersOf out=putCharacter (printRegistersOf before) byte
  context : PrintContextRep context out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point

private theorem name_head_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- A nonzero name byte executes a complete actual iteration at the canonical
firmware count. The six fixed steps are LODSB/TEST/JNE, CALL and the final
TEST/JS; the character certificate retains its own exact firmware count. -/
theorem print_name_head_execution_counted {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {byte : Byte} {rest : List Byte}
    (supply : PrintNameFirmwareSupply) (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (name : SymbolName before offset (byte::rest))
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+(byte::rest).length<(before.regs .sp).toNat-8)
    (byteAuxiliary pointerAuxiliary : Bool) :
    ∃ (firmware : PrintCharacterFirmware
        (printAtomCall (printAtomByte byteAuxiliary before)) world) (out : State) (after : BiosWorld),
      ArchitectureCore.Steps (firmware.count+6) before out ∧
      BiosExecution (firmware.count+6) before out world after
        ((characterRequests context byte).map BiosEvent.teletype) ∧
      PrintNameHeadPost context before out byte ∧
      SymbolName out offset (byte::rest) ∧
      SymbolName out (offset+1) rest ∧ out.regs .si=BitVec.ofNat 16 (offset+1) ∧
      after.keys=world.keys ∧ after.teletype=world.teletype++characterRequests context byte := by
  have head := print_symbol_name_head name source
  have nonzero : byte ≠ 0 := name.nonzero byte (by simp)
  have bytes := print_atom_byte_execution code entry direction byteAuxiliary world
  have bytePost := bytes.2.2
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
  obtain ⟨video⟩ := supply.provide (printAtomByte byteAuxiliary before) world bytePost.code byteEntry byteCS byteSS
    (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper)
  obtain ⟨callOut,after,callCpu,callBios,returnIp,returnStack,callName,charPost,caller⟩ :=
    print_atom_call_character_counted bytePost.code byteEntry byteCS byteDS byteSS
      (by rw [byteStack]; exact lower) (by rw [byteStack]; exact upper)
      byteContext byteName (by rw [byteStack]; exact separate) video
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
  have pointer := print_pointer_dispatch_execution charPost.code returnIp pointerAuxiliary after
  have frame := pointer.2.2
  have nextIp := print_pointer_dispatch_ip pointerAuxiliary returnIp sourceBound
  have calledAl : readByteReg (printAtomCall (printAtomByte byteAuxiliary before)) .al=byte := by
    change BitVec.ofNat 8 (((printAtomCall (printAtomByte byteAuxiliary before)).regs .ax).toNat/1)=byte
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
  have callRun : BiosExecution (1+video.count) (printAtomByte byteAuxiliary before) callOut world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    simpa only [sameByteAl] using callBios
  have run : BiosExecution (video.count+6) before (printPointerDispatch pointerAuxiliary callOut) world after
      ((characterRequests context byte).map BiosEvent.teletype) := by
    have composed := bios_execution_append bytes.2.1 (bios_execution_append callRun pointer.1)
    have countEqual : 3+(1+video.count+2)=video.count+6 := by omega
    rw [countEqual] at composed
    simpa only [List.nil_append,List.append_nil] using composed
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
  exact ⟨video,printPointerDispatch pointerAuxiliary callOut,after,bios_execution_steps run,run,
    post,nextName,print_symbol_name_tail nextName,nextSourceWord,charPost.queue,output⟩

/-- A nonzero name byte executes a complete actual iteration: LODSB/TEST/JNE,
CALL/PutChar/real firmware/RET, TEST SI/JS. The next174 state, SI advance,
raw register pair and reusable name/stack/byte frames are all derived.
No child interpreter machine theorem or successful next-loop state is assumed. -/
theorem print_name_head_execution {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {byte : Byte} {rest : List Byte}
    (supply : PrintNameFirmwareSupply) (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (name : SymbolName before offset (byte::rest))
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+(byte::rest).length<(before.regs .sp).toNat-8)
    (byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps (count+6) before out ∧
      BiosExecution (count+6) before out world after
        ((characterRequests context byte).map BiosEvent.teletype) ∧
      PrintNameHeadPost context before out byte ∧
      SymbolName out offset (byte::rest) ∧
      SymbolName out (offset+1) rest ∧ out.regs .si=BitVec.ofNat 16 (offset+1) ∧
      after.keys=world.keys ∧ after.teletype=world.teletype++characterRequests context byte := by
  obtain ⟨firmware,out,after,cpu,bios,post,wholeName,tailName,tailSource,queue,output⟩ :=
    print_name_head_execution_counted supply code entry cs ds ss direction lower upper rep name source separate
      byteAuxiliary pointerAuxiliary
  exact ⟨firmware.count,out,after,cpu,bios,post,wholeName,tailName,tailSource,queue,output⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_name_head_execution_counted
#print axioms SectorLisp.X86.print_name_head_execution
