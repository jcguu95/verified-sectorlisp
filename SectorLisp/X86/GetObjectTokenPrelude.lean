import SectorLisp.X86.GetObjectTokenCallSite
import SectorLisp.X86.PairlisFrames
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getObjectTokenCall (st : State) : State :=
  execute (.callRelative (BitVec.ofNat 16 0xff9d)) 3 st

theorem get_object_token_call_registers (st : State) :
    (getObjectTokenCall st).regs .sp=st.regs .sp-2 ∧
    (∀ reg, reg≠.sp → (getObjectTokenCall st).regs reg=st.regs reg) ∧
    (getObjectTokenCall st).segments=st.segments ∧ (getObjectTokenCall st).flags=st.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [getObjectTokenCall,execute,setReg,setIp,storeWord,setMemory,notSp]

theorem get_object_token_call_memory {st : State} (entry : st.ip=182) :
    (getObjectTokenCall st).memory=
      write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) 185 := by
  simp only [getObjectTokenCall,execute,setReg,setIp,storeWord,setMemory]
  rw [entry]
  rfl

/-- The actual182 CALL reaches86 and preserves heap/code under its own
bounded two-byte save interval. The unique result of every admitted one-step
trace is obtained from the byte certificate, not a calling-convention assumption. -/
theorem get_object_token_prelude_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (code : RuntimeCodeLoaded st) (entry : st.ip=182)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (getObjectTokenCall st) ∧
    BiosExecution 1 st (getObjectTokenCall st) world world [] ∧
    MachineHeap (getObjectTokenCall st) heap next ∧ RuntimeCodeLoaded (getObjectTokenCall st) ∧
    (getObjectTokenCall st).ip=86 ∧
    (∀ actual, ArchitectureCore.Steps 1 st actual → actual=getObjectTokenCall st) := by
  have layout : StackWordLayout st (st.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have heap := pairlis_call_heap rep layout (BitVec.ofNat 16 0xff9d) 3
  have loaded := call_runtime_loaded code layout (BitVec.ofNat 16 0xff9d) 3
  have calledIp : (getObjectTokenCall st).ip=86 := by
    change st.ip+3+BitVec.ofNat 16 0xff9d=86
    rw [entry]
    rfl
  have cpu : RuntimeCore.Steps 1 st (getObjectTokenCall st) :=
    .succ ⟨false,get_object_token_call_step code entry false⟩ (.zero _)
  have bios := bios_execution_base_steps cpu world
  refine ⟨ArchitectureCore.base_steps_lift cpu,bios,heap,loaded,calledIp,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    cases tail
    obtain ⟨auxiliary,same⟩ := get_object_token_call_actual code entry first
    have fixed : RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 st=getObjectTokenCall st := rfl
    exact same.trans fixed

/-- The saved return word is the actual182+3, so the completed GetToken
procedure returns to READ's CMPAL40 instruction at185. -/
theorem get_object_token_call_return_word {st : State} (entry : st.ip=182) :
    loadWord (getObjectTokenCall st) .ss ((getObjectTokenCall st).regs .sp)=185 := by
  change read16 (getObjectTokenCall st).memory (physical (st.segments .ss) (st.regs .sp-2))=185
  rw [get_object_token_call_memory entry]
  exact write16_at _ _ _

theorem get_object_token_call_byte_frame {st : State} (entry : st.ip=182)
    (ss : st.segments .ss=0x7c0) (lower : 514≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat≤point.toNat) :
    (getObjectTokenCall st).memory point=st.memory point := by
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have target : (physical (st.segments .ss) (st.regs .sp-2)).toNat=
      31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [get_object_token_call_memory entry]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega) outside

theorem get_object_token_call_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=182)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(st.regs .sp).toNat-2) : EvalMemoryRep semantic (getObjectTokenCall st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have heap := pairlis_call_heap rep.heap layout (BitVec.ofNat 16 0xff9d) 3
  have frame : AtomicBytesFrame semantic.atomicFields st (getObjectTokenCall st) := by
    intro symbol car cdr defined distance field
    have bounded := (rep.atomic symbol car cdr defined).1
    have below := fields symbol car cdr defined
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply get_object_token_call_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  refine ⟨heap,?_,((get_object_token_call_registers st).2.1 .bp (by decide)).trans rep.cache⟩
  apply atomic_fields_frame (after := getObjectTokenCall st) rep.atomic rep.heap.ds rfl frame
  intro symbol car cdr defined
  exact (rep.atomic symbol car cdr defined).2.1

theorem get_object_token_call_symbols {st : State} {records : List (Nat × List Byte)} {finish : Nat}
    (scan : SymbolScanRep st 0 records finish) (entry : st.ip=182)
    (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : finish<(st.regs .sp).toNat-2) :
    SymbolScanRep (getObjectTokenCall st) 0 records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := scan.bounded
    omega
  change (getObjectTokenCall st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=_
  apply get_object_token_call_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_call_registers
#print axioms SectorLisp.X86.get_object_token_call_memory
#print axioms SectorLisp.X86.get_object_token_prelude_execution
#print axioms SectorLisp.X86.get_object_token_call_return_word
#print axioms SectorLisp.X86.get_object_token_call_byte_frame
#print axioms SectorLisp.X86.get_object_token_call_eval_memory
#print axioms SectorLisp.X86.get_object_token_call_symbols
