import SectorLisp.X86.PrintDottedAtom
import SectorLisp.X86.PrintCloseHeapFrame

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def dottedTailRequests (context : PrintContext) (name : List Byte) : List TeletypeRequest :=
  (characterRequests context (BitVec.ofNat 8 249)++nameRequests context name)++
    characterRequests context (BitVec.ofNat 8 41)

def dottedTailRegisters (name : List Byte) (registers : PrintRegisters) : PrintRegisters :=
  putCharacter (nameRegisters name (putCharacter registers (BitVec.ofNat 8 249))) (BitVec.ofNat 8 41)

structure PrintDottedTailPost (printContext : PrintContext) (name : List Byte)
    (before out : State) (world after : BiosWorld) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  source : out.regs .si=before.regs .si+BitVec.ofNat 16 (name.length+1)
  pair : printRegistersOf out=dottedTailRegisters name (printRegistersOf before)
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintDottedBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++dottedTailRequests printContext name

/-- Closing uses the restored original SP and a six-byte INT area contained
in the already excluded ten-byte dotted save area. -/
theorem print_dotted_tail_bytes {context : PrintContext} {before middle out : State}
    {world between after : BiosWorld} {name : List Byte}
    (atom : PrintDottedAtomPost context name before middle world between)
    (close : PrintListClosePost context middle out between after)
    {point : Address} (protection : PrintDottedBootProtected before point) :
    out.memory point=before.memory point := by
  have closeProtected : PutCharBootProtected middle point := by
    unfold PutCharBootProtected
    rw [atom.stack]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr right
  exact (close.bytes point closeProtected).trans (atom.bytes point protection)

/-- Complete actual dotted-tail branch140 through the separator, finite
atom name, closing MOV145/XOR147 and real PutChar RET to the original caller.
Output order, raw registers, caller stack and heap are all derived. The
premises give finite firmware and readable names, not a printer endpoint.
The preceding list-head execution and full evaluator remain separate. -/
theorem print_dotted_tail_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary : Bool) :
    ∃ (characterFirmware : PrintCharacterFirmware (printAtomCall (printDottedCall before)) world)
        (characterOut : State) (characterAfter : BiosWorld) (nameCount : Nat)
        (middle : State) (between : BiosWorld)
        (closeFirmware : TeletypeFirmwareWitness
          (putCharRequestState (printListClosePrefix closeAuxiliary middle)) between)
        (out : State) (after : BiosWorld),
      PrintNameCountedCertificate context byteAuxiliary name
        (printPointerDispatch pointerAuxiliary characterOut) middle characterAfter between nameCount ∧
      ArchitectureCore.Steps
        ((2+(1+characterFirmware.count)+(2+nameCount))+(closeFirmware.firmwareCount+9)) before out ∧
      BiosExecution
        ((2+(1+characterFirmware.count)+(2+nameCount))+(closeFirmware.firmwareCount+9))
        before out world after ((dottedTailRequests context name).map BiosEvent.teletype) ∧
      PrintDottedTailPost context name before out world after ∧ MachineHeap out heap next := by
  obtain ⟨characterFirmware,characterOut,characterAfter,nameCount,middle,between,
      nameCertificate,firstCpu,firstBios,atom,middleHeap⟩ :=
    print_dotted_atom_execution_counted environment (world := world) heapRep code entry cs ss direction
      lower upper rep represented source separate firmwareAuxiliary byteAuxiliary pointerAuxiliary
  have middleLower : 518≤(middle.regs .sp).toNat := by
    rw [atom.stack]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [atom.stack]
    exact upper
  obtain ⟨closeFirmware,out,after,secondCpu,secondBios,close⟩ :=
    print_firmware_close_execution_counted environment (world := between) atom.code atom.entry
      ((congrFun atom.segments .cs).trans cs) ((congrFun atom.segments .ss).trans ss)
      middleLower middleUpper atom.context closeAuxiliary
  have run : BiosExecution
      ((2+(1+characterFirmware.count)+(2+nameCount))+(closeFirmware.firmwareCount+9))
      before out world after
      ((dottedTailRequests context name).map BiosEvent.teletype) := by
    simpa only [dottedTailRequests,List.map_append] using bios_execution_append firstBios secondBios
  have result : PrintDottedTailPost context name before out world after :=
    ⟨close.returned.trans (print_dotted_atom_caller_word atom ss upper),
      by rw [close.stack,atom.stack],
      (close.registers .si (by decide) (by decide) (by decide)).trans atom.source,
      by simpa only [dottedTailRegisters,atom.pair] using close.pair,close.context,close.code,close.segments.trans atom.segments,
      close.direction.trans atom.direction,close.interrupt.trans atom.interrupt,
      close.trap.trans atom.trap,
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans (atom.registers reg notAx notDx notSi notSp),
      fun point protection => print_dotted_tail_bytes atom close protection,
      close.queue.trans atom.queue,
      by simpa only [dottedTailRequests,atom.teletype,List.append_assoc] using close.teletype⟩
  exact ⟨characterFirmware,characterOut,characterAfter,nameCount,middle,between,closeFirmware,
    out,after,nameCertificate,bios_execution_steps run,run,result,
    print_close_heap middleHeap close middleUpper⟩

/-- Backward-compatible dotted-tail interface obtained by erasing separator,
name and closing firmware/count certificates. -/
theorem print_dotted_tail_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after ((dottedTailRequests context name).map BiosEvent.teletype) ∧
      PrintDottedTailPost context name before out world after ∧ MachineHeap out heap next := by
  obtain ⟨characterFirmware,characterOut,characterAfter,nameCount,middle,between,closeFirmware,
      out,after,nameCertificate,cpu,bios,post,heapOut⟩ :=
    print_dotted_tail_execution_counted environment (world := world) heapRep code entry cs ss direction
      lower upper rep represented source separate firmwareAuxiliary byteAuxiliary pointerAuxiliary closeAuxiliary
  exact ⟨(2+(1+characterFirmware.count)+(2+nameCount))+(closeFirmware.firmwareCount+9),
    out,after,cpu,bios,post,heapOut⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_tail_bytes
#print axioms SectorLisp.X86.print_dotted_tail_execution_counted
#print axioms SectorLisp.X86.print_dotted_tail_execution
