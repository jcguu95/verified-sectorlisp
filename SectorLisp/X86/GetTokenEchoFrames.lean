import SectorLisp.X86.GetTokenEchoPrelude
import SectorLisp.X86.GetTokenPrefix
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The true BP assignment updates the semantic cache to input AX. CALL
preserves the heap/frontier and low atomic fields below its actual save slot. -/
theorem get_token_echo_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=100)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2) :
    EvalMemoryRep (getTokenEchoState semantic st) (getTokenEchoCall st) := by
  have execution := get_token_echo_prelude_execution rep.heap code entry cs ss lower upper ⟨[],[]⟩
  have registers := get_token_echo_registers st
  refine ⟨?_,?_,registers.2.1⟩
  · change MachineHeap (getTokenEchoCall st) semantic.data.heap semantic.data.next
    exact execution.2.2.1
  · change AtomicFieldsRep semantic.atomicFields (getTokenEchoCall st) semantic.data.next
    apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun registers.2.2.2.1 .ds)
    · intro symbol car cdr defined distance field
      have extent := fields symbol car cdr defined
      have bounded := (rep.atomic symbol car cdr defined).1
      have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=31744+symbol+distance := by
        rw [rep.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      exact get_token_echo_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1

/-- High token bytes lie above the real two-byte CALL save interval. Their
NUL has not yet been claimed; it remains the later termination obligation. -/
theorem get_token_echo_prefix {st : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep st scratch token) (entry : st.ip=100)
    (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (high : 32768≤scratch) : TokenPrefixRep (getTokenEchoCall st) scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := rep.bound
    omega
  rw [(get_token_echo_registers st).2.2.2.1]
  exact (get_token_echo_byte_frame entry ss lower upper (Or.inr (by rw [point]; omega))).trans (rep.bytes i inside)

/-- The whole ordered symbol table survives echo entry, including its
terminal empty record below the CALL save slot. Existing duplicates retain
first-match order; no unordered table substitute is used. -/
theorem get_token_echo_symbol_scan {st : State} {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep st 0 records finish) (entry : st.ip=100)
    (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : finish<(st.regs .sp).toNat-2) : SymbolScanRep (getTokenEchoCall st) 0 records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro symbol name member
    have old := rep.names symbol name member
    have extent := symbol_scan_record_bounds rep.chain member
    refine ⟨symbolName_frame old.1 ?_,old.2⟩
    intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+i))).toNat=31744+symbol+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := old.1.bound
      omega
    rw [(get_token_echo_registers st).2.2.2.1]
    exact get_token_echo_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))
  · have point : (physical (st.segments .ds) (BitVec.ofNat 16 finish)).toNat=31744+finish := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := rep.bounded
      omega
    rw [(get_token_echo_registers st).2.2.2.1]
    exact (get_token_echo_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))).trans rep.terminal

/-- The saved105 echo return lies below the unchanged original caller words. -/
theorem get_token_echo_caller_word {st : State} (entry : st.ip=100)
    (ss : st.segments .ss=0x7c0) (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    {offset : Word} (above : (st.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord (getTokenEchoCall st) .ss offset=loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := get_token_echo_byte_frame entry ss lower upper (Or.inr (by rw [point]; omega))
  have second := get_token_echo_byte_frame entry ss lower upper (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(get_token_echo_registers st).2.2.2.1,first,second]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_eval_memory
#print axioms SectorLisp.X86.get_token_echo_prefix
#print axioms SectorLisp.X86.get_token_echo_symbol_scan
#print axioms SectorLisp.X86.get_token_echo_caller_word
