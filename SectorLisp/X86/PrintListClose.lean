import SectorLisp.X86.PrintListSites
import SectorLisp.X86.PrintCharacterBios

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printListCloseMove (before : State) : State :=
  RuntimeCore.execute false (printListSiteInstruction .close) 2 before

def printListClosePrefix (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (printListSiteInstruction .closeXor) 2 (printListCloseMove before)

structure PrintListClosePrefixPost (before out : State) : Prop where
  entry : out.ip=149
  character : readByteReg out .al=BitVec.ofNat 8 41
  code : RuntimeCodeLoaded out
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- The two real closing instructions derive ')' from46 XOR7. AF remains
arbitrary, and this is the shared actual XOR147, not a synthetic output opcode. -/
theorem print_list_close_prefix_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=145) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 2 before (printListClosePrefix auxiliary before) ∧
    BiosExecution 2 before (printListClosePrefix auxiliary before) world world [] ∧
    PrintListClosePrefixPost before (printListClosePrefix auxiliary before) := by
  have moveIp : (printListCloseMove before).ip=147 := by
    change before.ip+2=147
    rw [entry]
    rfl
  have moveCode : RuntimeCodeLoaded (printListCloseMove before) := code
  have first : RuntimeCore.Step before (printListCloseMove before) :=
    ⟨false,print_list_site_step code .close entry false⟩
  have second : RuntimeCore.Step (printListCloseMove before) (printListClosePrefix auxiliary before) :=
    ⟨auxiliary,print_list_site_step moveCode .closeXor moveIp auxiliary⟩
  have cpu : RuntimeCore.Steps 2 before (printListClosePrefix auxiliary before) :=
    .succ first (.succ second (.zero _))
  have atIp : (printListClosePrefix auxiliary before).ip=149 := by
    change (printListCloseMove before).ip+2=149
    rw [moveIp]
    rfl
  have moved : readByteReg (printListCloseMove before) .al=BitVec.ofNat 8 46 := by
    exact readByteReg_write_same before .al (BitVec.ofNat 8 46)
  have character : readByteReg (printListClosePrefix auxiliary before) .al=BitVec.ofNat 8 41 := by
    change readByteReg (writeByteReg (printListCloseMove before) .al
      (readByteReg (printListCloseMove before) .al ^^^ BitVec.ofNat 8 7)) .al= _
    rw [readByteReg_write_same,moved]
    decide
  have registers : ∀ reg, reg ≠ .ax → (printListClosePrefix auxiliary before).regs reg=before.regs reg := by
    intro reg notAx
    simp [printListClosePrefix,printListCloseMove,printListSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,byteXorData,wordLogicFlags,byteLogicFlags,byteMoveData,writeByteLocation,
      readByteSource,writeByteReg,byteRegWord,byteRegHigh,setFlags,setReg,setIp,notAx]
  have post : PrintListClosePrefixPost before (printListClosePrefix auxiliary before) :=
    ⟨atIp,character,code,rfl,rfl,registers,rfl,rfl,rfl⟩
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,post⟩

structure PrintListClosePost (printContext : PrintContext) (before out : State)
    (world after : BiosWorld) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  pair : printRegistersOf out=putCharacter (printRegistersOf before) (BitVec.ofNat 8 41)
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point, PutCharBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++characterRequests printContext (BitVec.ofNat 8 41)

private theorem close_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Close145/147 tail-transfers to the actual PutChar149. The submitted ')'
selects its real one-service path; finite firmware and RET return the original
caller word, raw AX/DX and six-byte protected frame. -/
theorem print_list_close_execution {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=145)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (auxiliary : Bool)
    (video : TeletypeFirmwareWitness (putCharRequestState (printListClosePrefix auxiliary before)) world) :
    ∃ out after,
      ArchitectureCore.Steps (video.firmwareCount+9) before out ∧
      BiosExecution (video.firmwareCount+9) before out world after
        ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) ∧
      PrintListClosePost context before out world after := by
  have start := print_list_close_prefix_execution code entry auxiliary world
  have prefixRun := start.2.2
  have prefixStack : (printListClosePrefix auxiliary before).regs .sp=before.regs .sp :=
    prefixRun.registers .sp (by decide)
  have requestFrame := put_char_request_frame (printListClosePrefix auxiliary before)
  have requestStack : (putCharRequestState (printListClosePrefix auxiliary before)).regs .sp=before.regs .sp :=
    (requestFrame.2.2.2.2.2 .sp (by decide)).trans prefixStack
  have requestSS : (putCharRequestState (printListClosePrefix auxiliary before)).segments .ss=0x7c0 :=
    ((congrFun requestFrame.2.2.2.1 .ss).trans (congrFun prefixRun.segments .ss)).trans ss
  have layout : InterruptLayout (putCharRequestState (printListClosePrefix auxiliary before)) :=
    ⟨requestSS,by rw [requestStack]; exact lower,by rw [requestStack]; exact upper⟩
  have notCr : readByteReg (printListClosePrefix auxiliary before) .al ≠ BitVec.ofNat 8 13 := by
    rw [prefixRun.character]
    decide
  have prefixCS : (printListClosePrefix auxiliary before).segments .cs=0x7c0 :=
    (congrFun prefixRun.segments .cs).trans cs
  have actual := put_char_single_execution prefixRun.code prefixRun.entry prefixCS layout notCr
    video.valid video.firmware video.returned video.service video.abi
  have prefixContext := close_context rep (prefixRun.registers .bx (by decide))
  have charPost := print_character_single_post prefixContext notCr actual.2.2
  have requestEq : video.request=⟨BitVec.ofNat 8 41,context.page,context.color⟩ := by
    rw [actual.2.2.request]
    unfold teletypeRequest
    rw [prefixRun.character,prefixContext.page,prefixContext.color]
  have closingRun : BiosExecution (video.firmwareCount+7) (printListClosePrefix auxiliary before)
      (putCharReturn (iretData video.exited)) world video.after
      ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) := by
    have byteNotCr : BitVec.ofNat 8 41 ≠ BitVec.ofNat 8 13 := by decide
    simpa only [requestEq,characterRequests,if_neg byteNotCr,List.map_cons,List.map_nil] using actual.2.1
  have run : BiosExecution (video.firmwareCount+9) before (putCharReturn (iretData video.exited)) world video.after
      ((characterRequests context (BitVec.ofNat 8 41)).map BiosEvent.teletype) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using
      bios_execution_append start.2.1 closingRun
  have returned : (putCharReturn (iretData video.exited)).ip=loadWord before .ss (before.regs .sp) := by
    rw [charPost.returned]
    unfold loadWord
    rw [prefixRun.memory,prefixRun.segments,prefixStack]
  have stack : (putCharReturn (iretData video.exited)).regs .sp=before.regs .sp+2 := by
    rw [charPost.stack,prefixStack]
  have pair : printRegistersOf (putCharReturn (iretData video.exited))=
      putCharacter (printRegistersOf before) (BitVec.ofNat 8 41) := by
    rw [charPost.pair,prefixRun.character]
    unfold putCharacter printRegistersOf
    rw [prefixRun.registers .dx (by decide)]
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp →
      (putCharReturn (iretData video.exited)).regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (prefixRun.registers reg notAx)
  have bytes : ∀ point, PutCharBootProtected before point →
      (putCharReturn (iretData video.exited)).memory point=before.memory point := by
    intro point protection
    have shifted : PutCharBootProtected (printListClosePrefix auxiliary before) point := by
      unfold PutCharBootProtected
      rw [prefixStack]
      exact protection
    exact (charPost.bytes point shifted).trans (congrFun prefixRun.memory point)
  have output : video.after.teletype=world.teletype++characterRequests context (BitVec.ofNat 8 41) := by
    rw [charPost.teletype,prefixRun.character]
  have post : PrintListClosePost context before (putCharReturn (iretData video.exited)) world video.after :=
    ⟨returned,stack,pair,charPost.context,charPost.code,charPost.segments.trans prefixRun.segments,registers,
      charPost.direction.trans prefixRun.direction,charPost.interrupt.trans prefixRun.interrupt,
      charPost.trap.trans prefixRun.trap,bytes,charPost.queue,output⟩
  exact ⟨putCharReturn (iretData video.exited),video.after,bios_execution_steps run,run,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_close_prefix_execution
#print axioms SectorLisp.X86.print_list_close_execution
