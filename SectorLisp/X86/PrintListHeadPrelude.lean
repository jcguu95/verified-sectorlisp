import SectorLisp.X86.PrintListSites
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printListSaveTail (before : State) : State :=
  execute (.push (.memory ⟨some .bx,some .si,0,.ds⟩)) 2 before

def printListLoadHead (before : State) : State :=
  execute (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩)) 2 (printListSaveTail before)

def printListHeadCall (before : State) : State :=
  execute (.callRelative (BitVec.ofNat 16 36)) 3 (printListLoadHead before)

/-- Only SI and SP change. The CAR word is read from the post-PUSH memory;
its agreement with the original represented heap is proved below. -/
theorem print_list_head_registers (before : State) :
    (printListHeadCall before).regs .sp=before.regs .sp-2-2 ∧
    (printListHeadCall before).regs .si=loadWord (printListSaveTail before) .ds (before.regs .si) ∧
    (∀ reg, reg ≠ .si → reg ≠ .sp → (printListHeadCall before).regs reg=before.regs reg) ∧
    (printListHeadCall before).segments=before.segments ∧
    (printListHeadCall before).flags=before.flags := by
  refine ⟨rfl,?_,?_,rfl,rfl⟩
  · simp [printListHeadCall,printListLoadHead,execute,readOperand,effectiveOffset,
      setIp,setReg,storeWord,setMemory]
  · intro reg notSi notSp
    simp [printListHeadCall,printListLoadHead,printListSaveTail,execute,
      setIp,setReg,storeWord,setMemory,writeOperand,notSi,notSp]

/-- The two actual stores save CDR at SP-2 and the head-call return131 at SP-4. -/
theorem print_list_head_memory {before : State} (entry : before.ip=124) :
    (printListHeadCall before).memory=
      write16 (write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
        (loadWord before .ds (before.regs .bx+before.regs .si)))
        (physical (before.segments .ss) (before.regs .sp-2-2)) 131 := by
  simp only [printListHeadCall,printListLoadHead,printListSaveTail,execute,
    readOperand,writeOperand,effectiveOffset,setIp,setReg,storeWord,setMemory,
    Option.map_some,Option.map_none,Option.getD_some,Option.getD_none]
  simp only [ite_true,ite_false,BitVec.add_zero]
  rw [entry]
  rfl

private theorem list_head_stack_offsets {before : State} (lower : 4≤(before.regs .sp).toNat) :
    (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 ∧
    (before.regs .sp-2-2).toNat=(before.regs .sp).toNat-4 := by
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  simp only [two]
  have first := word_decrement_toNat (before.regs .sp) 2 (by omega)
  have second := word_decrement_toNat (before.regs .sp-BitVec.ofNat 16 2) 2 (by rw [first]; omega)
  refine ⟨first,?_⟩
  rw [second,first]
  omega

/-- The later CALL store cannot overwrite the CDR saved by the PUSH. -/
theorem print_list_head_saved_tail {before : State} (entry : before.ip=124)
    (ss : before.segments .ss=0x7c0) (lower : 516≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    loadWord (printListHeadCall before) .ss (before.regs .sp-2)=
      loadWord before .ds (before.regs .bx+before.regs .si) := by
  have offsets := list_head_stack_offsets (before := before) (by omega)
  have first : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (before.segments .ss) (before.regs .sp-2-2)).toNat=
      31744+((before.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  have apart : WordApart (physical (before.segments .ss) (before.regs .sp-2))
      (physical (before.segments .ss) (before.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega)
      (by rw [first]; omega) (by rw [first,second]; omega))
  unfold loadWord
  rw [(print_list_head_registers before).2.2.2.1,print_list_head_memory entry]
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]
  rfl

theorem print_list_head_return_word {before : State} (entry : before.ip=124) :
    loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 := by
  change read16 (printListHeadCall before).memory
    (physical (before.segments .ss) (before.regs .sp-2-2))=131
  rw [print_list_head_memory entry]
  exact write16_at _ _ _

/-- The three-step prelude protects every byte outside its exact four-byte
save area, independently of any future recursive printer behavior. -/
theorem print_list_head_byte_frame {before : State} (entry : before.ip=124)
    (ss : before.segments .ss=0x7c0) (lower : 516≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((before.regs .sp).toNat-4) ∨
      31744+(before.regs .sp).toNat≤point.toNat) :
    (printListHeadCall before).memory point=before.memory point := by
  have offsets := list_head_stack_offsets (before := before) (by omega)
  have first : (physical (before.segments .ss) (before.regs .sp-2)).toNat=
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (before.segments .ss) (before.regs .sp-2-2)).toNat=
      31744+((before.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  rw [print_list_head_memory entry]
  rw [write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2-2))
    (lower := 31744+((before.regs .sp).toNat-4)) (upper := 31744+(before.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
    (lower := 31744+((before.regs .sp).toNat-4)) (upper := 31744+(before.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

private theorem list_load_head_heap {heap : Heap} {next : Nat} {before : State}
    (rep : MachineHeap (printListSaveTail before) heap next) :
    MachineHeap (printListLoadHead before) heap next := by
  refine ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr defined
  exact rep.encoded address car cdr defined

/-- Actual PUSH124/MOV126/CALL128 reach PutObject167 with CAR in SI,
encoded CDR saved above the real return word, and the same represented heap.
The proof derives the post-PUSH CAR read from heap/stack separation. -/
theorem print_list_head_prelude_execution {before : State} {heap : Heap} {next address : Nat}
    {car cdr : Ptr} (rep : MachineHeap before heap next) (cell : heap address=some (car,cdr))
    (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2) (world : BiosWorld) :
    ArchitectureCore.Steps 3 before (printListHeadCall before) ∧
    BiosExecution 3 before (printListHeadCall before) world world [] ∧
    RuntimeCodeLoaded (printListHeadCall before) ∧ MachineHeap (printListHeadCall before) heap next ∧
    (printListHeadCall before).ip=167 ∧
    (printListHeadCall before).regs .si=encodePtr car ∧
    loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr ∧
    loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 := by
  have offsets := list_head_stack_offsets (before := before) (by omega)
  have pushLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushHeap : MachineHeap (printListSaveTail before) heap next :=
    pairlis_push_heap rep pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushCode : RuntimeCodeLoaded (printListSaveTail before) :=
    push_runtime_loaded code pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushIp : (printListSaveTail before).ip=126 := by
    change before.ip+2=126
    rw [entry]
    rfl
  have loadIp : (printListLoadHead before).ip=128 := by
    change (printListSaveTail before).ip+2=128
    rw [pushIp]
    rfl
  have callLayout : StackWordLayout (printListLoadHead before) ((printListLoadHead before).regs .sp-2) :=
    stack_decrement_layout cs ss 2
      (by change 514≤(before.regs .sp-2).toNat; rw [offsets.1]; omega)
      (by change (before.regs .sp-2).toNat+1<32768; rw [offsets.1]; omega)
  have loadHeap := list_load_head_heap pushHeap
  have loadCode : RuntimeCodeLoaded (printListLoadHead before) := pushCode
  have callHeap : MachineHeap (printListHeadCall before) heap next :=
    pairlis_call_heap loadHeap callLayout (BitVec.ofNat 16 36) 3
  have callCode : RuntimeCodeLoaded (printListHeadCall before) :=
    call_runtime_loaded loadCode callLayout (BitVec.ofNat 16 36) 3
  have first : RuntimeCore.Step before (printListSaveTail before) :=
    ⟨false,print_list_site_step code .saveTail entry false⟩
  have second : RuntimeCore.Step (printListSaveTail before) (printListLoadHead before) :=
    ⟨false,print_list_site_step pushCode .head pushIp false⟩
  have third : RuntimeCore.Step (printListLoadHead before) (printListHeadCall before) :=
    ⟨false,print_list_site_step loadCode .callHead loadIp false⟩
  have cpu : RuntimeCore.Steps 3 before (printListHeadCall before) :=
    .succ first (.succ second (.succ third (.zero _)))
  have target : (printListHeadCall before).ip=167 := by
    change (printListLoadHead before).ip+3+BitVec.ofNat 16 36=167
    rw [loadIp]
    rfl
  have head : (printListHeadCall before).regs .si=encodePtr car := by
    rw [(print_list_head_registers before).2.1,source]
    exact (pushHeap.encoded address car cdr cell).1
  have tail : loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr := by
    rw [print_list_head_saved_tail entry ss lower upper,bx,source,
      show (2 : Word)+encodeCell address=encodeCell address+2 from BitVec.add_comm _ _]
    exact (rep.encoded address car cdr cell).2
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,
    callCode,callHeap,target,head,tail,print_list_head_return_word entry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_head_registers
#print axioms SectorLisp.X86.print_list_head_memory
#print axioms SectorLisp.X86.print_list_head_saved_tail
#print axioms SectorLisp.X86.print_list_head_return_word
#print axioms SectorLisp.X86.print_list_head_byte_frame
#print axioms SectorLisp.X86.print_list_head_prelude_execution
