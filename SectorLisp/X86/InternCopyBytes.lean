import SectorLisp.X86.RepMove
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def internCopy (st : State) := execute .repMovsb 2 st

private theorem intern_copy_numbers {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768) :
    (st.regs .si).toNat = scratch ∧ (st.regs .di).toNat = finish ∧ (st.regs .cx).toNat = length+1 ∧
      (st.regs .si).toNat+(st.regs .cx).toNat < 65536 ∧
      (st.regs .di).toNat+(st.regs .cx).toNat < 65536 := by
  have sourceNat : (st.regs .si).toNat = scratch := by rw [source]; simp only [BitVec.toNat_ofNat]; omega
  have destinationNat : (st.regs .di).toNat = finish := by rw [destination]; simp only [BitVec.toNat_ofNat]; omega
  have countNat : (st.regs .cx).toNat = length+1 := by rw [count]; simp only [BitVec.toNat_ofNat]; omega
  exact ⟨sourceNat,destinationNat,countNat,by rw [sourceNat,countNat]; omega,
    by rw [destinationNat,countNat]; omega⟩

/-- The copy action of actual REP MOVSB219 is the shared sequential RAM move;
its length is token bytes plus NUL, with explicit nonwrapping16-bit endpoints. -/
theorem intern_copy_memory {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768) :
    (internCopy st).memory = forwardCopyBytes (length+1) st.memory
      (physical 0x7c0 (BitVec.ofNat 16 finish)) (physical 0x7c0 (BitVec.ofNat 16 scratch)) := by
  have numbers := intern_copy_numbers source destination count sourceEnd destinationEnd
  rw [internCopy,execute_repMovsb]
  change (repMovsbData st).memory = _
  rw [repMovsbData,repMovsbLoop_memory _ st forward ds es numbers.2.2.2.1 numbers.2.2.2.2,
    numbers.2.2.1,destination,source]

private theorem intern_copy_physical_offset {base i : Nat} (bound : base+i < 65536) :
    physical 0x7c0 (BitVec.ofNat 16 (base+i)) =
      physical 0x7c0 (BitVec.ofNat 16 base)+BitVec.ofNat 20 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [physical_boot_toNat,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/-- Actual copied name bytes include the exact original token's terminating
NUL. Forward destination≤source ordering preserves the input snapshot, even
if the regions overlap; the actual write does not supply an assumed name. -/
theorem intern_copy_symbol_name {st : State} {scratch finish : Nat} {token : List Byte}
    (rep : ScratchTokenRep st scratch token)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (token.length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (order : finish ≤ scratch) (sourceEnd : scratch+token.length+1 < 65536)
    (destinationEnd : finish+token.length+1 < 32768) : SymbolName (internCopy st) finish token := by
  have bytes : ∀ i, i ≤ token.length →
      (internCopy st).memory (physical ((internCopy st).segments .ds) (BitVec.ofNat 16 (finish+i))) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) := by
    intro i inside
    have destinationAddress : (physical 0x7c0 (BitVec.ofNat 16 finish)).toNat = 31744+finish := by
      rw [physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have sourceAddress : (physical 0x7c0 (BitVec.ofNat 16 scratch)).toNat = 31744+scratch := by
      rw [physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have copied := forwardCopyBytes_byte (token.length+1) st.memory
      (physical 0x7c0 (BitVec.ofNat 16 finish)) (physical 0x7c0 (BitVec.ofNat 16 scratch))
      (by rw [destinationAddress,sourceAddress]; omega)
      (by rw [destinationAddress]; omega) (by rw [sourceAddress]; omega) i (by omega)
    have segments : (internCopy st).segments = st.segments := by
      rw [internCopy,execute_repMovsb]
      exact repMovsbData_segments st
    rw [segments,ds]
    rw [intern_copy_memory source destination count forward ds es sourceEnd destinationEnd,
      intern_copy_physical_offset (by omega : finish+i < 65536),
      intern_copy_physical_offset (by omega : scratch+i < 65536)]
    exact copied
  exact ⟨by omega,rep.nonzero,fun i inside => (bytes i (by omega)).trans (rep.bytes i inside),
    (bytes token.length (Nat.le_refl _)).trans rep.terminator⟩

/-- The write interval contains exactly the copied name and NUL. Every byte
outside it is preserved, including the next empty record at its endpoint. -/
theorem intern_copy_byte_frame {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    {point : Address} (outside : point.toNat < 31744+finish ∨ 31744+finish+length+1 ≤ point.toNat) :
    (internCopy st).memory point = st.memory point := by
  rw [intern_copy_memory source destination count forward ds es sourceEnd destinationEnd]
  have destinationAddress : (physical 0x7c0 (BitVec.ofNat 16 finish)).toNat = 31744+finish := by
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  apply forwardCopyBytes_frame
  intro i inside equal
  have number := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,destinationAddress] at number
  have small : i < 1048576 := by omega
  have total : 31744+finish+i < 1048576 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at number
  rcases outside with below | above <;> omega

/-- REP219 does not write the next empty record. Therefore its original zero
byte is an explicit environmental resource, rather than an invented zero-RAM
property. Its preservation follows from the proved actual destination frame. -/
theorem intern_copy_empty_frontier {st : State} {scratch finish : Nat} {token : List Byte}
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (token.length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+token.length+1 < 65536) (destinationEnd : finish+token.length+1 < 32768)
    (empty : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0) :
    (internCopy st).memory (physical ((internCopy st).segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0 := by
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat =
      31744+finish+token.length+1 := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have frame := intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) (Or.inr (by rw [point]; omega))
  have segments : (internCopy st).segments = st.segments := by
    rw [internCopy,execute_repMovsb]
    exact repMovsbData_segments st
  rw [segments,frame]
  exact empty

/-- One actual consumed REP MOVSB instruction at219, for every admitted
architectural transition. Its byte-copy representation is proved separately
above; subsequent POPCX/RET and copied-table/heap frames remain obligations. -/
theorem intern_copy_execution {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 219) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (internCopy st) ∧ BiosExecution 1 st (internCopy st) world world [] ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual → actual = internCopy st) := by
  have step : FullCore.step st = some (internCopy st) := by
    apply FullCore.runtime_step_window (instruction := .core .repMovsb) (length := 2)
      loaded 219 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 1 st (internCopy st) := .succ step (.zero _)
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,
    fun actual observed => ArchitectureCore.full_trace_exact full observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_copy_memory
#print axioms SectorLisp.X86.intern_copy_symbol_name
#print axioms SectorLisp.X86.intern_copy_byte_frame
#print axioms SectorLisp.X86.intern_copy_empty_frontier

#print axioms SectorLisp.X86.intern_copy_execution
