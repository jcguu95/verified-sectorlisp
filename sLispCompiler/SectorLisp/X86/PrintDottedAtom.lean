import SectorLisp.X86.PrintDottedCharacter
import SectorLisp.X86.PrintNameHeapFrame

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

structure PrintDottedAtomPost (printContext : PrintContext) (name : List Byte)
    (before out : State) (world after : BiosWorld) : Prop where
  entry : out.ip=145
  stack : out.regs .sp=before.regs .sp
  source : out.regs .si=before.regs .si+BitVec.ofNat 16 (name.length+1)
  pair : printRegistersOf out=nameRegisters name
    (putCharacter (printRegistersOf before) (BitVec.ofNat 8 249))
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintDottedBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++
    (characterRequests printContext (BitVec.ofNat 8 249)++nameRequests printContext name)

/-- Character and name execution use the same actual SP-2, so the ten-byte
protection remains valid through the atom loop and its real RET. -/
theorem print_dotted_atom_bytes {context : PrintContext} {before middle out : State}
    {world between after : BiosWorld} {name : List Byte}
    (lower : 522≤(before.regs .sp).toNat)
    (character : PrintDottedCharacterPost context before middle world between)
    (atom : PrintNamePost context name middle out between after)
    {point : Address} (protection : PrintDottedBootProtected before point) :
    out.memory point=before.memory point := by
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have nameProtected : PrintNameBootProtected middle point := by
    unfold PrintNameBootProtected
    rw [character.stack,decrement]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact (atom.bytes point nameProtected).trans (character.bytes point protection)

/-- The original caller word lies above both save intervals and survives
until145; the subsequent closing routine can therefore use its actual RET. -/
theorem print_dotted_atom_caller_word {context : PrintContext} {before out : State}
    {world after : BiosWorld} {name : List Byte}
    (post : PrintDottedAtomPost context name before out world after)
    (ss : before.segments .ss=0x7c0) (upper : (before.regs .sp).toNat+1<32768) :
    loadWord out .ss (out.regs .sp)=loadWord before .ss (before.regs .sp) := by
  have point : (physical (before.segments .ss) (before.regs .sp)).toNat=
      31744+(before.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) (before.regs .sp)+1).toNat=
      31744+(before.regs .sp).toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ss) (before.regs .sp))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ss) (before.regs .sp)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.stack,post.segments,first,second]

/-- The dotted separator and finite NUL-terminated atom name execute from
140 to145. The return target comes from the actual saved145 word, not a
supplied child-machine endpoint. Names and firmware resources are explicit;
closing and full evaluator refinement remain separate obligations. -/
theorem print_dotted_atom_execution_counted (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary : Bool) :
    ∃ (characterFirmware : PrintCharacterFirmware (printAtomCall (printDottedCall before)) world)
        (middle : State) (between : BiosWorld) (nameCount : Nat) (out : State) (after : BiosWorld),
      PrintNameCountedCertificate context byteAuxiliary name
        (printPointerDispatch pointerAuxiliary middle) out between after nameCount ∧
      ArchitectureCore.Steps (2+(1+characterFirmware.count)+(2+nameCount)) before out ∧
      BiosExecution (2+(1+characterFirmware.count)+(2+nameCount)) before out world after
        ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) ∧
      PrintDottedAtomPost context name before out world after ∧ MachineHeap out heap next := by
  obtain ⟨characterFirmware,middle,between,firstCpu,firstBios,character,middleHeap⟩ :=
    print_dotted_character_execution_counted environment (world := world)
      heapRep code entry cs ss lower upper rep firmwareAuxiliary
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have middleLower : 520≤(middle.regs .sp).toNat := by
    rw [character.stack,decrement]
    omega
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [character.stack,decrement]
    omega
  have middleSeparate : offset+name.length<(middle.regs .sp).toNat-8 := by
    rw [character.stack,decrement]
    omega
  have middleName := print_dotted_character_name represented heapRep.ds character separate
  have middleSource : middle.regs .si=BitVec.ofNat 16 offset := character.source.trans source
  have supply := print_firmware_name_supply environment firmwareAuxiliary
  obtain ⟨nameCount,out,after,nameCertificate,secondCpu,secondBios,atom⟩ :=
    print_atom_entry_execution_counted
    (world := between) supply character.code character.entry
    ((congrFun character.segments .cs).trans cs) middleHeap.ds
    ((congrFun character.segments .ss).trans ss) (character.direction.trans direction)
    middleLower middleUpper character.context middleName middleSource middleSeparate
    byteAuxiliary pointerAuxiliary
  have run : BiosExecution (2+(1+characterFirmware.count)+(2+nameCount)) before out world after
      ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) := by
    simpa only [List.map_append] using bios_execution_append firstBios secondBios
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have frame : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSi notSp
    exact (atom.registers reg notAx notDx notSi notSp).trans
      (character.registers reg notAx notDx notSp)
  have result : PrintDottedAtomPost context name before out world after :=
    ⟨atom.returned.trans character.savedReturn,
      by rw [atom.stack,character.stack]; exact stackCancel,
      by rw [atom.source,character.source],by rw [atom.pair,character.pair],
      atom.context,atom.code,atom.segments.trans character.segments,
      atom.direction.trans character.direction,atom.interrupt.trans character.interrupt,
      atom.trap.trans character.trap,frame,
      fun point protection => print_dotted_atom_bytes lower character atom protection,
      atom.queue.trans character.queue,
      by rw [atom.teletype,character.teletype,List.append_assoc]⟩
  refine ⟨characterFirmware,middle,between,nameCount,out,after,nameCertificate,
    bios_execution_steps run,run,result,
    print_name_heap middleHeap atom middleUpper⟩

/-- Backward-compatible dotted-atom interface erasing separator and name
count certificates. -/
theorem print_dotted_atom_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {before : State} {world : BiosWorld} {heap : Heap} {next offset : Nat}
    {name : List Byte} (heapRep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (source : before.regs .si=BitVec.ofNat 16 offset)
    (separate : offset+name.length<(before.regs .sp).toNat-10)
    (firmwareAuxiliary byteAuxiliary pointerAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 249)++nameRequests context name).map BiosEvent.teletype) ∧
      PrintDottedAtomPost context name before out world after ∧ MachineHeap out heap next := by
  obtain ⟨characterFirmware,middle,between,nameCount,out,after,certificate,cpu,bios,post,heapOut⟩ :=
    print_dotted_atom_execution_counted environment (world := world) heapRep code entry cs ss direction
      lower upper rep represented source separate firmwareAuxiliary byteAuxiliary pointerAuxiliary
  exact ⟨2+(1+characterFirmware.count)+(2+nameCount),out,after,cpu,bios,post,heapOut⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_atom_bytes
#print axioms SectorLisp.X86.print_dotted_atom_caller_word
#print axioms SectorLisp.X86.print_dotted_atom_execution_counted
#print axioms SectorLisp.X86.print_dotted_atom_execution
