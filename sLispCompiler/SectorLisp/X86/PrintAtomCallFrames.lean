import SectorLisp.X86.PrintAtomSites
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def printAtomCall (before : State) : State :=
  execute (.callRelative (BitVec.ofNat 16 0xffeb)) 3 before

theorem print_atom_call_registers (before : State) :
    (printAtomCall before).regs .sp=before.regs .sp-2 ∧
    (∀ reg, reg ≠ .sp → (printAtomCall before).regs reg=before.regs reg) ∧
    (printAtomCall before).segments=before.segments ∧
    (printAtomCall before).flags=before.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [printAtomCall,execute,setReg,setIp,storeWord,setMemory,notSp]

theorem print_atom_call_memory {before : State} (entry : before.ip=167) :
    (printAtomCall before).memory=
      write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) 170 := by
  simp only [printAtomCall,execute,setReg,setIp,storeWord,setMemory]
  rw [entry]
  rfl

/-- The saved word, not a calling-convention assumption, selects the real
post-PutChar continuation PrintObject170. -/
theorem print_atom_call_return_word {before : State} (entry : before.ip=167) :
    loadWord (printAtomCall before) .ss ((printAtomCall before).regs .sp)=170 := by
  change read16 (printAtomCall before).memory
    (physical (before.segments .ss) (before.regs .sp-2))=170
  rw [print_atom_call_memory entry]
  exact write16_at _ _ _

/-- Both actual CALL save bytes have their exact bounded interval. -/
theorem print_atom_call_byte_frame {before : State} (entry : before.ip=167)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((before.regs .sp).toNat-2) ∨
      31744+(before.regs .sp).toNat≤point.toNat) :
    (printAtomCall before).memory point=before.memory point := by
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have target : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [print_atom_call_memory entry]
  exact write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
    (lower := 31744+((before.regs .sp).toNat-2)) (upper := 31744+(before.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega) outside

theorem print_atom_call_name {before : State} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (entry : before.ip=167)
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separate : offset+name.length<(before.regs .sp).toNat-2) :
    SymbolName (printAtomCall before) offset name := by
  apply symbolName_frame represented
  intro i inside
  change (printAtomCall before).memory
    (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i)))= _
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := represented.bound
    omega
  apply print_atom_call_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

/-- Name bytes, including the terminating NUL, survive the full actual
character routine when strictly below its six-byte INT save interval. -/
theorem print_character_name {context : PrintContext} {before out : State}
    {world after : BiosWorld} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (ds : before.segments .ds=0x7c0)
    (post : PrintCharacterPost context before out world after)
    (separate : offset+name.length<(before.regs .sp).toNat-6) :
    SymbolName out offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [post.segments]
  have bounded := represented.bound
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,
    Or.inl (by rw [point]; omega)⟩

/-- All original caller words are above both the CALL save and BIOS slots. -/
theorem print_atom_call_caller_word {before : State} (entry : before.ip=167)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {offset : Word}
    (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord (printAtomCall before) .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := print_atom_call_byte_frame entry ss lower upper
    (point := physical (before.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := print_atom_call_byte_frame entry ss lower upper
    (point := physical (before.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  change read16 (printAtomCall before).memory (physical (before.segments .ss) offset)=
    read16 before.memory (physical (before.segments .ss) offset)
  unfold read16
  rw [first,second]

theorem print_character_caller_word {context : PrintContext} {before out : State}
    {world after : BiosWorld} (post : PrintCharacterPost context before out world after)
    (layout : InterruptLayout before) {offset : Word}
    (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord out .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [layout.ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ss) offset)
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ss) offset+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- CALL167 plus actual PutChar/BIOS execution at the canonical character
count. The extra one is the exact decoded CALL overhead; it is kept visible
for recursive printer cost composition. -/
theorem print_atom_call_character_counted {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (supply : PrintCharacterFirmware (printAtomCall before) world) :
    ∃ out after,
      ArchitectureCore.Steps (1+supply.count) before out ∧
      BiosExecution (1+supply.count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      out.ip=170 ∧ out.regs .sp=before.regs .sp ∧
      SymbolName out offset name ∧
      PrintCharacterPost context (printAtomCall before) out world after ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord out .ss caller=loadWord before .ss caller) := by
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
  have calledContext : PrintContextRep context (printAtomCall before) := by
    constructor
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/256)=context.page
      rw [registers.2.1 .bx (by decide)]
      exact rep.page
    · change BitVec.ofNat 8 (((printAtomCall before).regs .bx).toNat/1)=context.color
      rw [registers.2.1 .bx (by decide)]
      exact rep.color
  have calledName := print_atom_call_name represented entry ds ss (by omega) upper (by omega)
  have callRun := print_atom_site_execution code .call entry false world
  obtain ⟨out,after,cpu,bios,post⟩ :=
    print_character_realizes_counted calledCode calledIp calledLayout cs calledContext supply
  have callBios : BiosExecution 1 before (printAtomCall before) world world [] := callRun.2
  have whole := bios_execution_append callBios bios
  have sameAl : readByteReg (printAtomCall before) .al=readByteReg before .al := by
    change BitVec.ofNat 8 (((printAtomCall before).regs .ax).toNat/1)=
      BitVec.ofNat 8 ((before.regs .ax).toNat/1)
    rw [registers.2.1 .ax (by decide)]
  have run : BiosExecution (1+supply.count) before out world after
      ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) := by
    simpa only [List.nil_append,sameAl] using whole
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have outStack : out.regs .sp=before.regs .sp := by
    rw [post.stack,registers.1]
    exact stackCancel
  have outName : SymbolName out offset name :=
    print_character_name calledName ds post (by rw [registers.1,decrement]; omega)
  refine ⟨out,after,bios_execution_steps run,run,
    post.returned.trans (print_atom_call_return_word entry),outStack,outName,post,?_⟩
  intro caller above bound
  exact (print_character_caller_word post calledLayout (by rw [registers.1,decrement]; omega) bound).trans
    (print_atom_call_caller_word entry ss (by omega) upper above bound)

/-- CALL167 plus actual PutChar/BIOS execution returns to170 with the
original SP and name intact. The eight-byte name separation is exactly the
two-byte CALL save plus six-byte INT save, not a supplied printer result. -/
theorem print_atom_call_character {context : PrintContext} {before : State} {world : BiosWorld}
    {offset : Nat} {name : List Byte}
    (code : RuntimeCodeLoaded before) (entry : before.ip=167)
    (cs : before.segments .cs=0x7c0) (ds : before.segments .ds=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (rep : PrintContextRep context before) (represented : SymbolName before offset name)
    (separate : offset+name.length<(before.regs .sp).toNat-8)
    (supply : PrintCharacterFirmware (printAtomCall before) world) :
    ∃ count out after,
      ArchitectureCore.Steps (1+count) before out ∧
      BiosExecution (1+count) before out world after
        ((characterRequests context (readByteReg before .al)).map BiosEvent.teletype) ∧
      out.ip=170 ∧ out.regs .sp=before.regs .sp ∧
      SymbolName out offset name ∧
      PrintCharacterPost context (printAtomCall before) out world after ∧
      (∀ caller : Word, (before.regs .sp).toNat≤caller.toNat → caller.toNat+1<32768 →
        loadWord out .ss caller=loadWord before .ss caller) := by
  obtain ⟨out,after,cpu,bios,returned,stack,nameRep,post,callers⟩ :=
    print_atom_call_character_counted code entry cs ds ss lower upper rep represented separate supply
  exact ⟨supply.count,out,after,cpu,bios,returned,stack,nameRep,post,callers⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_call_registers
#print axioms SectorLisp.X86.print_atom_call_memory
#print axioms SectorLisp.X86.print_atom_call_return_word
#print axioms SectorLisp.X86.print_atom_call_byte_frame
#print axioms SectorLisp.X86.print_atom_call_name
#print axioms SectorLisp.X86.print_character_name
#print axioms SectorLisp.X86.print_atom_call_caller_word
#print axioms SectorLisp.X86.print_character_caller_word
#print axioms SectorLisp.X86.print_atom_call_character_counted
#print axioms SectorLisp.X86.print_atom_call_character
