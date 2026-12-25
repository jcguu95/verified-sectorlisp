import SectorLisp.X86.PrintNameFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- PutObject167's character prefix, before printing the SI object. Unlike
an atom-only helper this post requires no name for the object being printed. -/
structure PrintPutCharacterPost (printContext : PrintContext) (before out : State)
    (world after : BiosWorld) : Prop where
  entry : out.ip=170
  stack : out.regs .sp=before.regs .sp
  pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al)
  context : PrintContextRep printContext out
  code : RuntimeCodeLoaded out
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point
  queue : after.keys=world.keys
  teletype : after.teletype=world.teletype++characterRequests printContext (readByteReg before .al)

private theorem put_object_context {context : PrintContext} {before out : State}
    (rep : PrintContextRep context before) (bx : out.regs .bx=before.regs .bx) :
    PrintContextRep context out := by
  constructor
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.page
  · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using rep.color

/-- Actual CALL167/PutChar149/firmware/RET emits the submitted separator and
reaches PrintObject170 with the same SI and SP, for atoms or cons pointers.
Finite firmware and its independent ABI are the only service premises. -/
theorem print_put_character_execution_counted {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (supply : PrintCharacterFirmware (printAtomCall before) world) :
    ∃ out after,
      ArchitectureCore.Steps (1+supply.count) before out ∧
      BiosExecution (1+supply.count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintPutCharacterPost context before out world after := by
  have registers := print_atom_call_registers before
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have calledCode : RuntimeCodeLoaded (printAtomCall before) :=
    call_runtime_loaded code layout (BitVec.ofNat 16 0xffeb) 3
  have calledIp : (printAtomCall before).ip=149 := by
    change before.ip+3+BitVec.ofNat 16 0xffeb=149
    rw [entry]
    rfl
  have calledLayout : InterruptLayout (printAtomCall before) :=
    ⟨ss,by rw [registers.1,decrement]; omega,by rw [registers.1,decrement]; omega⟩
  have calledContext := put_object_context rep (registers.2.1 .bx (by decide))
  obtain ⟨out,after,cpu,bios,charPost⟩ :=
    print_character_realizes_counted calledCode calledIp calledLayout cs calledContext supply
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] :=
    (print_atom_site_execution code .call entry false world).2
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printAtomCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.1 .ax (by decide)]
  have run : BiosExecution (1+supply.count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using bios_execution_append callBios bios
  have pair : printRegistersOf out=putCharacter (printRegistersOf before) (readByteReg before .al) := by
    rw [charPost.pair,sameAl]
    unfold putCharacter printRegistersOf
    rw [registers.2.1 .dx (by decide)]
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have stack : out.regs .sp=before.regs .sp := by
    rw [charPost.stack,registers.1]
    exact stackCancel
  have output : after.teletype=world.teletype++characterRequests context (readByteReg before .al) := by
    rw [charPost.teletype,sameAl]
  have outRegisters : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp
    exact (charPost.registers reg notAx notDx notSp).trans (registers.2.1 reg notSp)
  have bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point := by
    intro point protection
    exact print_call_character_byte_frame entry ss lower upper charPost protection
  have post : PrintPutCharacterPost context before out world after :=
    ⟨charPost.returned.trans (print_atom_call_return_word entry),stack,pair,charPost.context,charPost.code,
      charPost.segments.trans registers.2.2.1,
      charPost.direction.trans (congrArg (fun f => f.direction) registers.2.2.2),
      charPost.interrupt.trans (congrArg (fun f => f.interrupt) registers.2.2.2),
      charPost.trap.trans (congrArg (fun f => f.trap) registers.2.2.2),
      outRegisters,bytes,charPost.queue,output⟩
  exact ⟨out,after,bios_execution_steps run,run,post⟩

/-- Backward-compatible PutChar interface obtained by erasing the supplied
firmware path's canonical count. -/
theorem print_put_character_execution {context : PrintContext} {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (supply : PrintCharacterFirmware (printAtomCall before) world) :
    ∃ count out after,
      ArchitectureCore.Steps (1+count) before out ∧
      BiosExecution (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      PrintPutCharacterPost context before out world after := by
  obtain ⟨out,after,cpu,bios,post⟩ :=
    print_put_character_execution_counted code entry cs ss lower upper rep supply
  exact ⟨supply.count,out,after,cpu,bios,post⟩

private theorem put_object_heap_field {context : PrintContext} {before out : State}
    {world after : BiosWorld} (post : PrintPutCharacterPost context before out world after)
    (ds : before.segments .ds=0x7c0) (upper : (before.regs .sp).toNat+1<32768)
    {address : Nat} (bound : address<8192) (distance : Nat) (field : distance≤2) :
    loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance)=
      loadWord before .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have point : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat=
      64512+4*address+distance := by
    rw [ds,cellField_toNat bound distance field]
  have next : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat=
      64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- Actual separator output retains every represented cons cell and the
heap frontier, so the following PrintObject reads the same CAR/CDR graph. -/
theorem print_put_character_heap {context : PrintContext} {before out : State}
    {world after : BiosWorld} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (post : PrintPutCharacterPost context before out world after)
    (upper : (before.regs .sp).toNat+1<32768) : MachineHeap out heap next := by
  refine ⟨(congrFun post.segments .ds).trans rep.ds,rep.capacity,
    (post.registers .cx (by decide) (by decide) (by decide)).trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr defined
  have bound : address<8192 := Nat.lt_trans (rep.domain address car cdr defined) rep.capacity
  have first := put_object_heap_field post rep.ds upper bound 0 (by decide)
  have second := put_object_heap_field post rep.ds upper bound 2 (by decide)
  have carWord : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by
    simpa using first
  exact ⟨carWord.trans (rep.encoded address car cdr defined).1,
    second.trans (rep.encoded address car cdr defined).2⟩

/-- Heap, atomic fields and BP survive the complete character prefix. Atomic
read extents have their own separation from the actual eight-byte save area. -/
theorem print_put_character_eval_memory {context : PrintContext} {before out : State}
    {world after : BiosWorld} {semantic : AssemblyLisp.EvalState}
    (rep : EvalMemoryRep semantic before) (post : PrintPutCharacterPost context before out world after)
    (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-8) : EvalMemoryRep semantic out := by
  refine ⟨print_put_character_heap rep.heap post upper,?_,
    (post.registers .bp (by decide) (by decide) (by decide)).trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun post.segments .ds)
  · intro symbol car cdr defined distance field
    have extent := fields symbol car cdr defined
    have bounded := (rep.atomic symbol car cdr defined).1
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
  · intro symbol car cdr defined
    exact (rep.atomic symbol car cdr defined).2.1

end SectorLisp.X86

#print axioms SectorLisp.X86.print_put_character_execution_counted
#print axioms SectorLisp.X86.print_put_character_execution
#print axioms SectorLisp.X86.print_put_character_heap
#print axioms SectorLisp.X86.print_put_character_eval_memory
