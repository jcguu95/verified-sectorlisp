import SectorLisp.X86.GetListTailPrelude
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem get_list_tail_offsets {st : State} (lower : 4≤(st.regs .sp).toNat) :
    (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 ∧
      (st.regs .sp-2-2).toNat=(st.regs .sp).toNat-4 := by
  refine ⟨word_decrement_toNat (st.regs .sp) 2 (by omega),?_⟩
  rw [←(get_list_tail_prep_registers st).1]
  exact get_list_tail_prep_stack_nat lower

/-- Both exact stack stores preserve every byte outside their four-byte
interval, including all upper heap and original higher caller bytes. -/
theorem get_list_tail_prep_byte_frame {st : State} (entry : st.ip=298)
    (ss : st.segments .ss=0x7c0) (lower : 516≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((st.regs .sp).toNat-4) ∨ 31744+(st.regs .sp).toNat≤point.toNat) :
    (getListTailCall st).memory point=st.memory point := by
  have offsets := get_list_tail_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat=31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat=31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  rw [get_list_tail_prep_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- CALL299 saves below the head word written by PUSH298. The complete
head pointer remains in the exact word that xCons will later POP. -/
theorem get_list_tail_prep_saved_head {st : State} (entry : st.ip=298)
    (ss : st.segments .ss=0x7c0) (lower : 516≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) :
    loadWord (getListTailCall st) .ss (st.regs .sp-2)=st.regs .ax := by
  have offsets := get_list_tail_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat=31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat=31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp-2))
      (physical (st.segments .ss) (st.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega) (by rw [first]; omega) (by rw [first,second]; omega))
  change read16 (getListTailCall st).memory (physical (st.segments .ss) (st.regs .sp-2))=st.regs .ax
  rw [get_list_tail_prep_memory entry,
    read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]

/-- Initial atomic fields below the four-byte stack floor and the actual
heap-frame theorem reconstruct the complete recursive evaluator state. -/
theorem get_list_tail_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=298)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-4)
    (world : BiosWorld) :
    EvalMemoryRep semantic (getListTailCall st) := by
  have actual := get_list_tail_prep_execution rep.heap code entry cs ss lower upper world
  have bytes : AtomicBytesFrame semantic.atomicFields st (getListTailCall st) := by
    intro symbol car cdr defined distance bounded
    have limit := (rep.atomic symbol car cdr defined).1
    have below := fields symbol car cdr defined
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact get_list_tail_prep_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))
  refine ⟨actual.2.2.1,?_,((get_list_tail_prep_registers st).2.1 .bp (by decide)).trans rep.cache⟩
  apply atomic_fields_frame (after := getListTailCall st) rep.atomic rep.heap.ds rfl bytes
  intro symbol car cdr defined
  exact (rep.atomic symbol car cdr defined).2.1

/-- The complete ordered name table, including the terminal empty byte,
survives both actual saves below the explicit stack floor. -/
theorem get_list_tail_prep_symbols {st : State} {records : List (Nat × List Byte)} {finish : Nat}
    (scan : SymbolScanRep st 0 records finish) (entry : st.ip=298)
    (ds : st.segments .ds=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : finish<(st.regs .sp).toNat-4) : SymbolScanRep (getListTailCall st) 0 records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := scan.bounded
    omega
  change (getListTailCall st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=_
  exact get_list_tail_prep_byte_frame entry ss lower upper (Or.inl (by rw [point]; omega))

/-- All original higher caller words are outside the two real stores. -/
theorem get_list_tail_prep_caller_word {st : State} (entry : st.ip=298)
    (ss : st.segments .ss=0x7c0) (lower : 516≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) {offset : Word}
    (above : (st.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord (getListTailCall st) .ss offset=loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := get_list_tail_prep_byte_frame entry ss lower upper
    (point := physical (st.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := get_list_tail_prep_byte_frame entry ss lower upper
    (point := physical (st.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  change read16 (getListTailCall st).memory (physical (st.segments .ss) offset)=read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_tail_prep_byte_frame
#print axioms SectorLisp.X86.get_list_tail_prep_saved_head
#print axioms SectorLisp.X86.get_list_tail_prep_eval_memory
#print axioms SectorLisp.X86.get_list_tail_prep_symbols
#print axioms SectorLisp.X86.get_list_tail_prep_caller_word
