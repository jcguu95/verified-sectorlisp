import SectorLisp.X86.PrintListSites
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printDottedMove (before : State) : State :=
  RuntimeCore.execute false (printListSiteInstruction .dot) 2 before

def printDottedCall (before : State) : State :=
  execute (.callRelative (BitVec.ofNat 16 22)) 3 (printDottedMove before)

/-- The actual MOV changes AL only; the subsequent CALL changes SP and IP
and saves the continuation. SI remains the actual dotted-tail atom pointer. -/
theorem print_dotted_registers (before : State) :
    (printDottedCall before).regs .sp=before.regs .sp-2 ∧
    (printDottedCall before).regs .ax=
      BitVec.ofNat 16 (249+256*((before.regs .ax).toNat/256)) ∧
    (∀ reg, reg ≠ .ax → reg ≠ .sp → (printDottedCall before).regs reg=before.regs reg) ∧
    (printDottedCall before).segments=before.segments ∧
    (printDottedCall before).flags=before.flags := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro reg notAx notSp
  simp [printDottedCall,printDottedMove,printListSiteInstruction,RuntimeCore.execute,
    execute,byteMoveData,writeByteLocation,writeByteReg,byteRegWord,
    byteRegHigh,setReg,setIp,storeWord,setMemory,notAx,notSp]

theorem print_dotted_character (before : State) :
    readByteReg (printDottedCall before) .al=BitVec.ofNat 8 249 := by
  have callAx : (printDottedCall before).regs .ax=(printDottedMove before).regs .ax := by
    simp [printDottedCall,execute,setIp,setReg,storeWord,setMemory]
  have moved : readByteReg (printDottedMove before) .al=BitVec.ofNat 8 249 :=
    readByteReg_write_same before .al (BitVec.ofNat 8 249)
  simpa only [readByteReg,byteRegWord,byteRegHigh,callAx] using moved

/-- The only memory mutation is the actual CALL save of return145. -/
theorem print_dotted_memory {before : State} (entry : before.ip=140) :
    (printDottedCall before).memory=
      write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) 145 := by
  simp only [printDottedCall,execute,setReg,setIp,storeWord,setMemory]
  change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
    (before.ip+2+3)= _
  rw [entry]
  rfl

theorem print_dotted_return_word {before : State} (entry : before.ip=140) :
    loadWord (printDottedCall before) .ss ((printDottedCall before).regs .sp)=145 := by
  change read16 (printDottedCall before).memory
    (physical (before.segments .ss) (before.regs .sp-2))=145
  rw [print_dotted_memory entry]
  exact write16_at _ _ _

theorem print_dotted_byte_frame {before : State} (entry : before.ip=140)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((before.regs .sp).toNat-2) ∨
      31744+(before.regs .sp).toNat≤point.toNat) :
    (printDottedCall before).memory point=before.memory point := by
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have target : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [print_dotted_memory entry]
  exact write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
    (lower := 31744+((before.regs .sp).toNat-2)) (upper := 31744+(before.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega) outside

/-- Names, including their terminating NUL, are protected below the real
CALL slot. The stronger ten-byte separation for firmware is composed later. -/
theorem print_dotted_name {before : State} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (entry : before.ip=140)
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separate : offset+name.length<(before.regs .sp).toNat-2) :
    SymbolName (printDottedCall before) offset name := by
  apply symbolName_frame represented
  intro i inside
  change (printDottedCall before).memory
    (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i)))= _
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat=
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := represented.bound
    omega
  apply print_dotted_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

/-- Both actual CPU steps reach PutObject167, preserving the represented
heap and saving145. No recursive printer endpoint or firmware result is an
input: this is just the fixed MOV140/CALL142 prelude. -/
theorem print_dotted_prelude_execution {before : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=140) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) (world : BiosWorld) :
    ArchitectureCore.Steps 2 before (printDottedCall before) ∧
    BiosExecution 2 before (printDottedCall before) world world [] ∧
    RuntimeCodeLoaded (printDottedCall before) ∧ MachineHeap (printDottedCall before) heap next ∧
    (printDottedCall before).ip=167 ∧
    (printDottedCall before).regs .si=before.regs .si ∧
    readByteReg (printDottedCall before) .al=BitVec.ofNat 8 249 ∧
    loadWord (printDottedCall before) .ss ((printDottedCall before).regs .sp)=145 := by
  have moveIp : (printDottedMove before).ip=142 := by
    change before.ip+2=142
    rw [entry]
    rfl
  have moveCode : RuntimeCodeLoaded (printDottedMove before) := code
  have moveHeap : MachineHeap (printDottedMove before) heap next := by
    refine ⟨rep.ds,rep.capacity,?_,rep.domain,rep.children,?_⟩
    · exact rep.frontier
    · intro address car cdr cell
      exact rep.encoded address car cdr cell
  have layout : StackWordLayout (printDottedMove before) ((printDottedMove before).regs .sp-2) :=
    stack_decrement_layout (st := printDottedMove before) cs ss 2 lower upper
  have callCode : RuntimeCodeLoaded (printDottedCall before) :=
    call_runtime_loaded moveCode layout (BitVec.ofNat 16 22) 3
  have callHeap : MachineHeap (printDottedCall before) heap next :=
    pairlis_call_heap moveHeap layout (BitVec.ofNat 16 22) 3
  have first : RuntimeCore.Step before (printDottedMove before) :=
    ⟨false,print_list_site_step code .dot entry false⟩
  have second : RuntimeCore.Step (printDottedMove before) (printDottedCall before) :=
    ⟨false,print_list_site_step moveCode .callTail moveIp false⟩
  have cpu : RuntimeCore.Steps 2 before (printDottedCall before) :=
    .succ first (.succ second (.zero _))
  have target : (printDottedCall before).ip=167 := by
    change (printDottedMove before).ip+3+BitVec.ofNat 16 22=167
    rw [moveIp]
    rfl
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,
    callCode,callHeap,target,(print_dotted_registers before).2.2.1 .si (by decide) (by decide),
    print_dotted_character before,print_dotted_return_word entry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_dotted_registers
#print axioms SectorLisp.X86.print_dotted_character
#print axioms SectorLisp.X86.print_dotted_memory
#print axioms SectorLisp.X86.print_dotted_return_word
#print axioms SectorLisp.X86.print_dotted_byte_frame
#print axioms SectorLisp.X86.print_dotted_name
#print axioms SectorLisp.X86.print_dotted_prelude_execution
