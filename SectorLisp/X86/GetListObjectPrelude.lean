import SectorLisp.X86.GetListObjectCallSite
import SectorLisp.X86.PairlisFrames
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86
set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getListObjectCall (st : State) : State :=
  execute (.callRelative (BitVec.ofNat 16 0xff8f)) 3 st

theorem get_list_object_call_registers (st : State) :
    (getListObjectCall st).regs .sp=st.regs .sp-2 ∧
    (∀ reg, reg≠.sp → (getListObjectCall st).regs reg=st.regs reg) ∧
    (getListObjectCall st).segments=st.segments ∧ (getListObjectCall st).flags=st.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [getListObjectCall,execute,setReg,setIp,storeWord,setMemory,notSp]

theorem get_list_object_call_memory {st : State} (entry : st.ip=295) :
    (getListObjectCall st).memory=
      write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) 298 := by
  simp only [getListObjectCall,execute,setReg,setIp,storeWord,setMemory]
  rw [entry]
  rfl

/-- The actual295 CALL reaches185 and preserves heap/code under its own
bounded two-byte save interval. The unique result of every admitted one-step
trace is obtained from the byte certificate, not a calling-convention assumption. -/
theorem get_list_object_prelude_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (code : RuntimeCodeLoaded st) (entry : st.ip=295)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (getListObjectCall st) ∧
    BiosExecution 1 st (getListObjectCall st) world world [] ∧
    MachineHeap (getListObjectCall st) heap next ∧ RuntimeCodeLoaded (getListObjectCall st) ∧
    (getListObjectCall st).ip=185 ∧
    (∀ actual, ArchitectureCore.Steps 1 st actual → actual=getListObjectCall st) := by
  have layout : StackWordLayout st (st.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have heap := pairlis_call_heap rep layout (BitVec.ofNat 16 0xff8f) 3
  have loaded := call_runtime_loaded code layout (BitVec.ofNat 16 0xff8f) 3
  have calledIp : (getListObjectCall st).ip=185 := by
    change st.ip+3+BitVec.ofNat 16 0xff8f=185
    rw [entry]
    rfl
  have cpu : RuntimeCore.Steps 1 st (getListObjectCall st) :=
    .succ ⟨false,get_list_object_call_step code entry false⟩ (.zero _)
  have bios := bios_execution_base_steps cpu world
  refine ⟨ArchitectureCore.base_steps_lift cpu,bios,heap,loaded,calledIp,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    cases tail
    obtain ⟨auxiliary,same⟩ := get_list_object_call_actual code entry first
    have fixed : RuntimeCore.execute auxiliary getListObjectCallInstruction 3 st=getListObjectCall st := rfl
    exact same.trans fixed

/-- The saved return word is the actual295+3, so the completed GetObject
procedure returns to GetList's PUSH AX instruction at298. -/
theorem get_list_object_call_return_word {st : State} (entry : st.ip=295) :
    loadWord (getListObjectCall st) .ss ((getListObjectCall st).regs .sp)=298 := by
  change read16 (getListObjectCall st).memory (physical (st.segments .ss) (st.regs .sp-2))=298
  rw [get_list_object_call_memory entry]
  exact write16_at _ _ _

theorem get_list_object_call_byte_frame {st : State} (entry : st.ip=295)
    (ss : st.segments .ss=0x7c0) (lower : 514≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat≤point.toNat) :
    (getListObjectCall st).memory point=st.memory point := by
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have target : (physical (st.segments .ss) (st.regs .sp-2)).toNat=
      31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [get_list_object_call_memory entry]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega) outside

theorem get_list_object_call_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=295)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(st.regs .sp).toNat-2) : EvalMemoryRep semantic (getListObjectCall st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have heap := pairlis_call_heap rep.heap layout (BitVec.ofNat 16 0xff8f) 3
  have frame : AtomicBytesFrame semantic.atomicFields st (getListObjectCall st) := by
    intro symbol car cdr defined distance field
    have bounded := (rep.atomic symbol car cdr defined).1
    have below := fields symbol car cdr defined
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply get_list_object_call_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  refine ⟨heap,?_,((get_list_object_call_registers st).2.1 .bp (by decide)).trans rep.cache⟩
  apply atomic_fields_frame (after := getListObjectCall st) rep.atomic rep.heap.ds rfl frame
  intro symbol car cdr defined
  exact (rep.atomic symbol car cdr defined).2.1

theorem get_list_object_call_symbols {st : State} {records : List (Nat × List Byte)} {finish : Nat}
    (scan : SymbolScanRep st 0 records finish) (entry : st.ip=295)
    (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : finish<(st.regs .sp).toNat-2) :
    SymbolScanRep (getListObjectCall st) 0 records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := scan.bounded
    omega
  change (getListObjectCall st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=_
  apply get_list_object_call_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_object_call_registers
#print axioms SectorLisp.X86.get_list_object_call_memory
#print axioms SectorLisp.X86.get_list_object_prelude_execution
#print axioms SectorLisp.X86.get_list_object_call_return_word
#print axioms SectorLisp.X86.get_list_object_call_byte_frame
#print axioms SectorLisp.X86.get_list_object_call_eval_memory
#print axioms SectorLisp.X86.get_list_object_call_symbols
