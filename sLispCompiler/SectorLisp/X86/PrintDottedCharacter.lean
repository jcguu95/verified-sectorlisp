import SectorLisp.X86.PrintDottedPrelude
import SectorLisp.X86.PrintPutCharacter
import SectorLisp.X86.PrintFirmwareEnvironment

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The actual dotted CALL and the character routine need ten stack bytes:
return145, return170 and the six-byte interrupt frame. -/
def PrintDottedBootProtected (before : State) (point : Address) : Prop :=
  31744≤point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+((before.regs .sp).toNat-10) ∨
      31744+(before.regs .sp).toNat≤point.toNat)

structure PrintDottedCharacterPost (printContext : PrintContext) (before out : State)
    (world after : BiosWorld) : Prop where
  entry : out.ip=170
  stack : out.regs .sp=before.regs .sp-2
  source : out.regs .si=before.regs .si
  savedReturn : loadWord out .ss (out.regs .sp)=145
  pair : printRegistersOf out=putCharacter (printRegistersOf before) (BitVec.ofNat 8 249)
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintDottedBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++characterRequests printContext (BitVec.ofNat 8 249)

/-- Transport the actual eight-byte character frame through CALL142's
additional two-byte save. No future atom-printer frame is assumed here. -/
theorem print_dotted_character_bytes {context : PrintContext} {before out : State}
    {world after : BiosWorld} (entry : before.ip=140) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (post : PrintPutCharacterPost context (printDottedCall before) out world after)
    {point : Address} (protection : PrintDottedBootProtected before point) :
    out.memory point=before.memory point := by
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledStack := (print_dotted_registers before).1
  have characterProtected : PrintNameBootProtected (printDottedCall before) point := by
    unfold PrintNameBootProtected
    rw [calledStack,decrement]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have callOutside : point.toNat<31744+((before.regs .sp).toNat-2) ∨
      31744+(before.regs .sp).toNat≤point.toNat := by
    rcases protection.2.2 with left | right
    · exact Or.inl (by omega)
    · exact Or.inr right
  exact (post.bytes point characterProtected).trans
    (print_dotted_byte_frame entry ss (by omega) upper callOutside)

/-- The character routine's protected upper bytes retain the actual145
word written by CALL142, ready for the later atom RET. -/
theorem print_dotted_character_return_word {context : PrintContext} {before out : State}
    {world after : BiosWorld} (entry : before.ip=140) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (post : PrintPutCharacterPost context (printDottedCall before) out world after) :
    loadWord out .ss (out.regs .sp)=145 := by
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledStack := (print_dotted_registers before).1
  have same := print_name_caller_word post.segments ss post.bytes
    (offset := (printDottedCall before).regs .sp) (Nat.le_refl _)
    (by rw [calledStack,decrement]; omega)
  rw [post.stack,same]
  exact print_dotted_return_word entry

/-- The dotted atom's actual name and NUL remain readable below the full
ten-byte prelude/character save area. -/
theorem print_dotted_character_name {context : PrintContext} {before out : State}
    {world after : BiosWorld} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (ds : before.segments .ds=0x7c0)
    (post : PrintDottedCharacterPost context before out world after)
    (separate : offset+name.length<(before.regs .sp).toNat-10) : SymbolName out offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [post.segments]
  have bounded := represented.bound
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩

private theorem dotted_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Actual MOV140/CALL142/CALL167/PutChar149/firmware/RET emits249 and
reaches170. The uniform firmware environment is independent of Lisp output;
SI, the145 continuation and the entire represented heap are derived frames. -/
theorem print_dotted_character_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next : Nat}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) (rep : PrintContextRep context before)
    (auxiliary : Bool) :
    ∃ (firmware : PrintCharacterFirmware (printAtomCall (printDottedCall before)) world)
        (out : State) (after : BiosWorld),
      ArchitectureCore.Steps (2+(1+firmware.count)) before out ∧
      BiosExecution (2+(1+firmware.count)) before out world after
        ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) ∧
      PrintDottedCharacterPost context before out world after ∧ MachineHeap out heap next := by
  have prelude := print_dotted_prelude_execution heapRep code entry cs ss (by omega) upper world
  have registers := print_dotted_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledLower : 520≤((printDottedCall before).regs .sp).toNat := by
    rw [registers.1,decrement]
    omega
  have calledUpper : ((printDottedCall before).regs .sp).toNat+1<32768 := by
    rw [registers.1,decrement]
    omega
  have supply := print_firmware_name_supply environment auxiliary
  obtain ⟨firmware⟩ := supply.provide (printDottedCall before) world prelude.2.2.1
    prelude.2.2.2.2.1 cs ss calledLower calledUpper
  have calledContext := dotted_context rep (registers.2.2.1 .bx (by decide) (by decide))
  obtain ⟨out,after,cpu,bios,post⟩ := print_put_character_execution_counted
    prelude.2.2.1 prelude.2.2.2.2.1 cs ss calledLower calledUpper calledContext firmware
  have run : BiosExecution (2+(1+firmware.count)) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,print_dotted_character] using bios_execution_append prelude.2.1 bios
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (BitVec.ofNat 8 249) := by
    rw [post.pair,print_dotted_character]
    unfold putCharacter printRegistersOf
    rw [registers.2.2.1 .dx (by decide) (by decide)]
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (post.registers reg notAx notDx notSp).trans (registers.2.2.1 reg notAx notSp)
  have result : PrintDottedCharacterPost context before out world after :=
    ⟨post.entry,post.stack.trans registers.1,frame .si (by decide) (by decide) (by decide),
      print_dotted_character_return_word entry ss lower upper post,pair,post.context,post.code,
      post.segments.trans registers.2.2.2.1,
      post.direction.trans (congrArg (fun f => f.direction) registers.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) registers.2.2.2.2),frame,
      fun point protection => print_dotted_character_bytes entry ss lower upper post protection,
      post.queue,by rw [post.teletype,print_dotted_character]⟩
  exact ⟨firmware,out,after,bios_execution_steps run,run,result,
    print_put_character_heap prelude.2.2.2.1 post calledUpper⟩

/-- Backward-compatible dotted-character interface obtained by erasing the
actual separator firmware witness. -/
theorem print_dotted_character_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next : Nat}
    (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) (rep : PrintContextRep context before)
    (auxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 249)).map BiosEvent.teletype) ∧
      PrintDottedCharacterPost context before out world after ∧ MachineHeap out heap next := by
  obtain ⟨firmware,out,after,cpu,bios,post,heapOut⟩ :=
    print_dotted_character_execution_counted environment (world := world)
      heapRep code entry cs ss lower upper rep auxiliary
  exact ⟨2+(1+firmware.count),out,after,cpu,bios,post,heapOut⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_character_bytes
#print axioms SectorLisp.X86.print_dotted_character_return_word
#print axioms SectorLisp.X86.print_dotted_character_name
#print axioms SectorLisp.X86.print_dotted_character_execution_counted
#print axioms SectorLisp.X86.print_dotted_character_execution
