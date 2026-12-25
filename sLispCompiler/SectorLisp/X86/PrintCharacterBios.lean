import SectorLisp.AssemblyPrint
import SectorLisp.X86.PutCharSingle
import SectorLisp.X86.PutCharCr
import SectorLisp.X86.BiosFirmwareWitness

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def printRegistersOf (machine : State) : PrintRegisters :=
  ⟨machine.regs .ax,machine.regs .dx⟩

structure PrintContextRep (context : PrintContext) (machine : State) : Prop where
  page : readByteReg machine .bh=context.page
  color : readByteReg machine .bl=context.color

/-- Writing actual AL agrees with the semantic high-byte-preserving update. -/
theorem print_replace_low (machine : State) (byte : Byte) :
    (writeByteReg machine .al byte).regs .ax=
      replaceLow (machine.regs .ax) byte := by
  simp [writeByteReg,byteRegWord,byteRegHigh,setReg,replaceLow,Nat.add_comm]

/-- The fixed MOV AH,0Eh builds the full request word from the submitted AL. -/
theorem print_request_word (machine : State) :
    (putCharRequestState machine).regs .ax=
      BitVec.ofNat 16 (0x0e00+(readByteReg machine .al).toNat) := by
  change (writeByteReg machine .ah (BitVec.ofNat 8 14)).regs .ax= _
  simp [writeByteReg,byteRegWord,byteRegHigh,setReg,readByteReg,
    BitVec.toNat_ofNat,Nat.add_comm]

private theorem print_request_context {context : PrintContext} {machine : State}
    (rep : PrintContextRep context machine) :
    teletypeRequest machine=⟨readByteReg machine .al,context.page,context.color⟩ := by
  unfold teletypeRequest
  rw [rep.page,rep.color]

private theorem print_context_frame {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Common semantic and caller frame for PutChar149, including its actual
RET. This post is derived from existing CPU/BIOS proofs, not supplied by a
firmware witness. Interpreter byte protection retains the real INT slots. -/
structure PrintCharacterPost (printContext : PrintContext) (before out : State)
    (world after : BiosWorld) : Prop where
  pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al)
  context : PrintContextRep printContext out
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++characterRequests printContext (readByteReg before .al)
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point

/-- General non-CR bridge; the symbol, list marker and caller IP are unrestricted. -/
theorem print_character_single_post {context : PrintContext} {before out : State}
    {request : TeletypeRequest} {world after : BiosWorld}
    (rep : PrintContextRep context before)
    (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
    (post : PutCharSinglePost before out request world after) :
    PrintCharacterPost context before out world after := by
  have dx : out.regs .dx=BitVec.ofNat 16 (0x0e00+(readByteReg before .al).toNat) := by
    rw [post.lookahead,print_request_word]
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    change PrintRegisters.mk (out.regs .ax) (out.regs .dx)=
      PrintRegisters.mk (before.regs .dx)
        (BitVec.ofNat 16 (0x0e00+(if readByteReg before .al=BitVec.ofNat 8 13 then 10
          else (readByteReg before .al).toNat)))
    rw [if_neg notCr]
    rw [post.accumulator,dx]
  have requestEq := post.request.trans (print_request_context rep)
  have output : after.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [post.teletype,requestEq]
    simp only [characterRequests,if_neg notCr]
  exact ⟨pair,print_context_frame rep (post.registers .bx (by decide) (by decide) (by decide)),
    post.queue,output,post.returned,post.stack,post.code,post.segments,post.registers,
    post.direction,post.interrupt,post.trap,post.bytes⟩

/-- The LF input is an actual intermediate CPU fact, obtained below from the
first CR service and XOR path. It is not a chosen final AX/DX or output trace. -/
theorem print_character_cr_post {context : PrintContext} {before out lfStart : State}
    {crRequest lfRequest : TeletypeRequest} {world after : BiosWorld}
    (rep : PrintContextRep context before)
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (lf : readByteReg lfStart .al=BitVec.ofNat 8 10)
    (post : PutCharCrPost before out lfStart crRequest lfRequest world after) :
    PrintCharacterPost context before out world after := by
  have dx : out.regs .dx=BitVec.ofNat 16 (0x0e00+10) := by
    rw [post.lookahead,print_request_word,lf]
    rfl
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    change PrintRegisters.mk (out.regs .ax) (out.regs .dx)=
      PrintRegisters.mk (before.regs .dx)
        (BitVec.ofNat 16 (0x0e00+(if readByteReg before .al=BitVec.ofNat 8 13 then 10
          else (readByteReg before .al).toNat)))
    rw [if_pos cr]
    rw [post.accumulator,dx]
  have firstEq := post.firstRequest.trans (print_request_context rep)
  have secondEq : lfRequest=⟨BitVec.ofNat 8 10,context.page,context.color⟩ := by
    rw [post.secondRequest,print_request_context rep]
  have output : after.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [post.teletype,firstEq,secondEq]
    simp only [characterRequests,if_pos cr]
  exact ⟨pair,print_context_frame rep (post.registers .bx (by decide) (by decide) (by decide)),
    post.queue,output,post.returned,post.stack,post.code,post.segments,post.registers,
    post.direction,post.interrupt,post.trap,post.bytes⟩

/-- Input-dependent finite firmware supply. The second CR witness starts at
the actual first witness's LF state. No interpreter return or semantic result
is an input to this supply. The ABI itself is the existing independent one. -/
inductive PrintCharacterFirmware (before : State) (world : BiosWorld) : Type where
  | single (notCr : readByteReg before .al ≠ BitVec.ofNat 8 13)
      (video : TeletypeFirmwareWitness (putCharRequestState before) world)
  | cr (isCr : readByteReg before .al=BitVec.ofNat 8 13)
      (first : TeletypeFirmwareWitness (putCharRequestState before) world) (auxiliary : Bool)
      (second : TeletypeFirmwareWitness
        (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)

/-- Exact instruction count realized by a supplied character firmware path.
The constants include all non-firmware PutChar instructions through RET. -/
def PrintCharacterFirmware.count {before : State} {world : BiosWorld} :
    PrintCharacterFirmware before world → Nat
  | .single _ video => video.firmwareCount+7
  | .cr _ first _ second => first.firmwareCount+second.firmwareCount+13

private theorem print_request_layout {before : State} (layout : InterruptLayout before) :
    InterruptLayout (putCharRequestState before) := by
  have moved := put_char_request_frame before
  exact ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩

/-- Both service paths realize the new PRINT character semantics at the
exact count recorded by their firmware certificate. This is the numeric
bridge needed by recursive printer cost composition. -/
theorem print_character_realizes_counted {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (supply : PrintCharacterFirmware before world) :
    ∃ out after,
      ArchitectureCore.Steps supply.count before out ∧
      BiosExecution supply.count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after := by
  cases supply with
  | single notCr video =>
    have actual := put_char_single_execution code entry cs (print_request_layout layout) notCr
      video.valid video.firmware video.returned video.service video.abi
    have post := print_character_single_post rep notCr actual.2.2
    have requestEq := actual.2.2.request.trans (print_request_context rep)
    refine ⟨putCharReturn (iretData video.exited),video.after,?_,?_,post⟩
    · simpa only [PrintCharacterFirmware.count] using actual.1
    · simpa only [PrintCharacterFirmware.count,characterRequests,if_neg notCr,
        List.map_cons,List.map_nil,requestEq] using actual.2.1
  | cr isCr first auxiliary second =>
    have firstActual := put_char_cr_prefix_execution code entry cs (print_request_layout layout) isCr
      first.valid first.firmware first.returned first.service first.abi auxiliary
    have actual := put_char_cr_execution code entry cs (print_request_layout layout) isCr
      first.valid first.firmware first.returned first.service first.abi auxiliary
      second.valid second.firmware second.returned second.service second.abi
    have post := print_character_cr_post rep isCr firstActual.2.2.character actual.2.2
    have firstEq := actual.2.2.firstRequest.trans (print_request_context rep)
    have secondEq : second.request=⟨BitVec.ofNat 8 10,context.page,context.color⟩ := by
      rw [actual.2.2.secondRequest,print_request_context rep]
    refine ⟨putCharReturn (iretData second.exited),second.after,?_,?_,post⟩
    · simpa only [PrintCharacterFirmware.count] using actual.1
    · simpa only [PrintCharacterFirmware.count,characterRequests,if_pos isCr,
        List.map_cons,List.map_nil,firstEq,secondEq] using actual.2.1

/-- Both service paths realize the new PRINT character semantics using
actual decoded MOV/INT/firmware/IRET/CMP/branch/XOR/XCHG/RET execution.
There is no scanner-specific stop IP and no child interpreter machine IH. -/
theorem print_character_realizes {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (rep : PrintContextRep context before) (supply : PrintCharacterFirmware before world) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintCharacterPost context before out world after := by
  obtain ⟨out,after,cpu,bios,post⟩ :=
    print_character_realizes_counted code entry layout cs rep supply
  exact ⟨supply.count,out,after,cpu,bios,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_replace_low
#print axioms SectorLisp.X86.print_request_word
#print axioms SectorLisp.X86.print_character_single_post
#print axioms SectorLisp.X86.print_character_cr_post
#print axioms SectorLisp.X86.print_character_realizes_counted
#print axioms SectorLisp.X86.print_character_realizes
