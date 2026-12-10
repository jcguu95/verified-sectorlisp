import SectorLisp.X86.PutCharBiosCall
import SectorLisp.X86.AssemblyFrame
import SectorLisp.X86.GetTokenPrefix
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Common frame of a completed PutChar procedure, including the real RET.
AX/DX may exchange and SP may advance; BP/CX and the remaining registers are
preserved. Firmware memory changes outside protected interpreter bytes are
allowed. This frame is derived from concrete serviced procedure proofs. -/
structure PutCharProcedureFrame (before out : State) : Prop where
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bytes : ∀ point : Address, PutCharBootProtected before point → out.memory point=before.memory point

private theorem put_char_procedure_heap_field {before out : State} 
    (layout : InterruptLayout before) (post : PutCharProcedureFrame before out)
    (ds : before.segments .ds=0x7c0) {address : Nat} (bound : address<8192)
    (distance : Nat) (field : distance≤2) :
    loadWord out .ds (encodeCell address+BitVec.ofNat 16 distance)=
      loadWord before .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have point : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat=64512+4*address+distance := by
    rw [ds,cellField_toNat bound distance field]
  have next : (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat=64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have upper := layout.upper
  have first := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance))
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- The completed serviced PutChar procedure retains the whole allocated heap and
cache. Atomic read extents must lie below the true six-byte INT slot; their
unchanged bytes do not stand in for their independent child-pointer bounds. -/
theorem put_char_procedure_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    
    (rep : EvalMemoryRep semantic before) (layout : InterruptLayout before)
    (post : PutCharProcedureFrame before out)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-6) :
    EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(post.registers .bp (by decide) (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide) (by decide) (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    have bound : address<8192 := Nat.lt_trans (rep.heap.domain address car cdr defined) rep.heap.capacity
    have first := put_char_procedure_heap_field layout post rep.heap.ds bound 0 (by decide)
    have second := put_char_procedure_heap_field layout post rep.heap.ds bound 2 (by decide)
    have carFrame : loadWord out .ds (encodeCell address)=loadWord before .ds (encodeCell address) := by simpa using first
    exact ⟨carFrame.trans (rep.heap.encoded address car cdr defined).1,
      second.trans (rep.heap.encoded address car cdr defined).2⟩
  · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun post.segments .ds)
    · intro symbol car cdr defined distance field
      have extent := fields symbol car cdr defined
      have bounded := (rep.atomic symbol car cdr defined).1
      have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=31744+symbol+distance := by
        rw [rep.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1

/-- Runtime instructions lie below the INT save slot derived from SP≥518.
The returned CS is proved by actual saved-word/IRET reads in the call theorem. -/
theorem put_char_procedure_code {before out : State} 
    (layout : InterruptLayout before) (post : PutCharProcedureFrame before out)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0) : RuntimeCodeLoaded out := by
  intro i inside
  have point : (physical (before.segments .cs) (BitVec.ofNat 16 i)).toNat=31744+i := by
    rw [cs,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have lower := layout.lower
  rw [post.segments,post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩]
  exact code i inside

/-- Caller words at and above the original SP survive the real INT save
below SP and the independent firmware protected-byte frame. -/
theorem put_char_procedure_caller_word {before out : State} 
    (layout : InterruptLayout before) (post : PutCharProcedureFrame before out)
    {offset : Word} (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord out .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by rw [layout.ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := post.bytes (physical (before.segments .ss) offset)
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := post.bytes (physical (before.segments .ss) offset+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [post.segments,first,second]

/-- A high scratch prefix survives the complete serviced PutChar procedure. It remains
unterminated until the real MOV[DI],BH later supplies the NUL. -/
theorem put_char_procedure_prefix {before out : State} 
    {scratch : Nat} {token : List Byte} (rep : TokenPrefixRep before scratch token)
    (layout : InterruptLayout before) (post : PutCharProcedureFrame before out)
    (ds : before.segments .ds=0x7c0) (high : 32768≤scratch) : TokenPrefixRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := rep.bound
    omega
  have upper := layout.upper
  rw [post.segments,post.bytes _ ⟨by rw [point]; omega,by rw [point]; have bounded := rep.bound; omega,
    Or.inr (by rw [point]; omega)⟩]
  exact rep.bytes i inside

/-- Whole ordered symbol records and the terminal zero survive the selected
teletype firmware when they lie below its real six-byte interrupt save slot.
This keeps name order and first-match lookup rather than only symbol IDs. -/
theorem put_char_procedure_symbol_scan {before out : State} 
    {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep before 0 records finish) (layout : InterruptLayout before)
    (post : PutCharProcedureFrame before out) (ds : before.segments .ds=0x7c0)
    (separate : finish<(before.regs .sp).toNat-6) : SymbolScanRep out 0 records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro symbol name member
    have old := rep.names symbol name member
    have extent := symbol_scan_record_bounds rep.chain member
    refine ⟨symbolName_frame old.1 ?_,old.2⟩
    intro i inside
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+i))).toNat=31744+symbol+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := old.1.bound
      omega
    rw [post.segments]
    exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
  · have point : (physical (before.segments .ds) (BitVec.ofNat 16 finish)).toNat=31744+finish := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := rep.bounded
      omega
    rw [post.segments]
    exact (post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩).trans rep.terminal

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_procedure_eval_memory
#print axioms SectorLisp.X86.put_char_procedure_code
#print axioms SectorLisp.X86.put_char_procedure_caller_word
#print axioms SectorLisp.X86.put_char_procedure_prefix
#print axioms SectorLisp.X86.put_char_procedure_symbol_scan
