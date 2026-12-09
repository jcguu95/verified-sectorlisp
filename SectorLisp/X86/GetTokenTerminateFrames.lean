import SectorLisp.X86.GetTokenTerminate
import SectorLisp.X86.AssemblyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem token_terminate_field {st : State} {next address : Nat}
    (capacity : next<8192) (old : address<next) (ds : st.segments .ds=0x7c0)
    (scratch : 32768+4*next ≤ (st.regs .di).toNat) (distance : Nat) (field : distance≤2) :
    loadWord (getTokenTerminate st) .ds (encodeCell address+BitVec.ofNat 16 distance)=
      loadWord st .ds (encodeCell address+BitVec.ofNat 16 distance) := by
  have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
    rw [ds,physical_boot_toNat]
  have point : (physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)).toNat=64512+4*address+distance := by
    rw [ds,cellField_toNat (by omega) distance field]
  have nextPoint : (physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1).toNat=64512+4*address+distance+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first : physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance) ≠ physical (st.segments .ds) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [point,target] at numeric
    omega
  have second : physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)+1 ≠ physical (st.segments .ds) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [nextPoint,target] at numeric
    omega
  unfold loadWord read16
  change read16 (getTokenTerminate st).memory (physical (st.segments .ds) (encodeCell address+BitVec.ofNat 16 distance)) = _
  unfold read16
  rw [get_token_terminate_byte_frame first,get_token_terminate_byte_frame second]

/-- Token scratch at or above the actual heap frontier touches no allocated
cell, and no represented low atomic field. Child bounds remain explicit. -/
theorem get_token_terminate_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st)
    (scratch : 32768+4*semantic.data.next ≤ (st.regs .di).toNat) : EvalMemoryRep semantic (getTokenTerminate st) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    have old := rep.heap.domain address car cdr defined
    have first := token_terminate_field rep.heap.capacity old rep.heap.ds scratch 0 (by decide)
    have second := token_terminate_field rep.heap.capacity old rep.heap.ds scratch 2 (by decide)
    refine ⟨?_,second.trans (rep.heap.encoded address car cdr defined).2⟩
    have carFrame : loadWord (getTokenTerminate st) .ds (encodeCell address)=loadWord st .ds (encodeCell address) := by
      simpa using first
    exact carFrame.trans (rep.heap.encoded address car cdr defined).1
  · apply atomic_fields_frame rep.atomic rep.heap.ds (by rfl)
    · intro symbol car cdr defined distance field
      have bounded := (rep.atomic symbol car cdr defined).1
      have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat=31744+symbol+distance := by
        rw [rep.heap.ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        omega
      have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
        rw [rep.heap.ds,physical_boot_toNat]
      apply get_token_terminate_byte_frame
      intro equal
      have numeric := congrArg BitVec.toNat equal
      rw [point,target] at numeric
      omega
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1
  · exact rep.cache

/-- The high scratch write preserves both bytes of every low caller/stack
word. Segment and word wrap conditions are derived independently. -/
theorem get_token_terminate_stack_word {st : State} (ds : st.segments .ds=0x7c0)
    (ss : st.segments .ss=0x7c0) (scratch : 32768 ≤ (st.regs .di).toNat)
    {offset : Word} (bound : offset.toNat+1<32768) :
    loadWord (getTokenTerminate st) .ss offset=loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have nextPoint : (physical (st.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by rw [ds,physical_boot_toNat]
  have first : physical (st.segments .ss) offset ≠ physical (st.segments .ds) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [point,target] at numeric
    omega
  have second : physical (st.segments .ss) offset+1 ≠ physical (st.segments .ds) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [nextPoint,target] at numeric
    omega
  change read16 (getTokenTerminate st).memory (physical (st.segments .ss) offset)=_
  unfold loadWord read16
  rw [get_token_terminate_byte_frame first,get_token_terminate_byte_frame second]

/-- A high token terminator preserves all executable offsets0..470. -/
theorem get_token_terminate_code {st : State} (code : RuntimeCodeLoaded st)
    (cs : st.segments .cs=0x7c0) (ds : st.segments .ds=0x7c0) (lower : 471 ≤ (st.regs .di).toNat) :
    RuntimeCodeLoaded (getTokenTerminate st) := by
  intro i inside
  have point : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat=31744+i := by
    rw [cs,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
    rw [ds,physical_boot_toNat]
  have apart : physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments .ds) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [point,target] at numeric
    omega
  change ((getTokenTerminate st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat=binaryByte i
  rw [get_token_terminate_byte_frame apart]
  exact code i inside

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_terminate_eval_memory
#print axioms SectorLisp.X86.get_token_terminate_stack_word
#print axioms SectorLisp.X86.get_token_terminate_code
