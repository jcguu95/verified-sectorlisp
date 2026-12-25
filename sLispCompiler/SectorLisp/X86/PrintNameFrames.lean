import SectorLisp.X86.PrintAtomDispatch

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Common protection for the name loop at its original SP: two CALL bytes
and six INT bytes are excluded. The ABI may still change memory outside the
interpreter window. -/
def PrintNameBootProtected (before : State) (point : Address) : Prop :=
  31744≤point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+((before.regs .sp).toNat-8) ∨
      31744+(before.regs .sp).toNat≤point.toNat)

/-- A represented nonempty name yields the remaining NUL-terminated suffix
at the next actual byte offset, retaining all of its nonzero/bounds facts. -/
theorem print_symbol_name_tail {before : State} {offset : Nat} {byte : Byte} {rest : List Byte}
    (name : SymbolName before offset (byte::rest)) :
    SymbolName before (offset+1) rest := by
  refine ⟨by have bound := name.bound; simp only [List.length_cons] at bound; omega,?_,?_,?_⟩
  · intro value member
    exact name.nonzero value (List.mem_cons_of_mem byte member)
  · intro i inside
    have old := name.bytes (i+1) (by simp only [List.length_cons]; omega)
    simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old
  · have old := name.terminator
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old

/-- The first byte is derived from represented RAM and SI, not passed as a
chosen output of LODSB. -/
theorem print_symbol_name_head {before : State} {offset : Nat} {byte : Byte} {rest : List Byte}
    (name : SymbolName before offset (byte::rest)) (source : before.regs .si=BitVec.ofNat 16 offset) :
    before.memory (physical (before.segments .ds) (before.regs .si))=byte := by
  rw [source]
  have old := name.bytes 0 (by simp)
  simpa using old

theorem print_control_name {before out : State} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (frame : PrintAtomControlFrame before out) :
    SymbolName out offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [frame.segments,frame.memory]

theorem print_byte_name {before out : State} {offset : Nat} {name : List Byte}
    (represented : SymbolName before offset name) (frame : PrintAtomBytePost before out) :
    SymbolName out offset name := by
  apply symbolName_frame represented
  intro i inside
  rw [frame.segments,frame.memory]

/-- The common eight-byte frame composes the CALL write with the full
character routine's independent six-byte firmware protection. -/
theorem print_call_character_byte_frame {context : PrintContext} {before out : State}
    {world after : BiosWorld} (entry : before.ip=167) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (post : PrintCharacterPost context (printAtomCall before) out world after)
    {point : Address} (protection : PrintNameBootProtected before point) :
    out.memory point=before.memory point := by
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have characterProtected : PutCharBootProtected (printAtomCall before) point := by
    unfold PutCharBootProtected
    rw [(print_atom_call_registers before).1,decrement]
    rcases protection with ⟨low,high,outside⟩
    exact ⟨low,high,by rcases outside with below|above <;> omega⟩
  have callOutside : point.toNat<31744+((before.regs .sp).toNat-2) ∨
      31744+(before.regs .sp).toNat≤point.toNat := by
    rcases protection.2.2 with below|above
    · exact Or.inl (by omega)
    · exact Or.inr above
  exact (post.bytes point characterProtected).trans
    (print_atom_call_byte_frame entry ss (by omega) upper callOutside)

/-- A complete iteration has the original SP, so the same protected region
can be reused inductively without growing an assumed memory frame. -/
theorem print_name_protection_transport {before out : State}
    (stack : out.regs .sp=before.regs .sp) {point : Address}
    (protection : PrintNameBootProtected before point) :
    PrintNameBootProtected out point := by
  unfold PrintNameBootProtected
  rw [stack]
  exact protection

/-- Byte frames above the original SP preserve the real caller word. -/
theorem print_name_caller_word {before out : State}
    (segments : out.segments=before.segments) (ss : before.segments .ss=0x7c0)
    (bytes : ∀ point, PrintNameBootProtected before point → out.memory point=before.memory point)
    {offset : Word} (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord out .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := bytes (physical (before.segments .ss) offset)
    ⟨by rw [point]; omega,by rw [point]; omega,Or.inr (by rw [point]; omega)⟩
  have second := bytes (physical (before.segments .ss) offset+1)
    ⟨by rw [next]; omega,by rw [next]; omega,Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [segments,first,second]

/-- Uniform finite firmware availability at the actual CALL states admitted
by the name-loop resources. Its witnesses describe only firmware execution,
service observation and ABI; they contain no successful printer endpoint. -/
structure PrintNameFirmwareSupply : Prop where
  provide : ∀ (before : State) (world : BiosWorld), RuntimeCodeLoaded before → before.ip=167 →
    before.segments .cs=0x7c0 → before.segments .ss=0x7c0 →
    520≤(before.regs .sp).toNat → (before.regs .sp).toNat+1<32768 →
    Nonempty (PrintCharacterFirmware (printAtomCall before) world)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_symbol_name_tail
#print axioms SectorLisp.X86.print_symbol_name_head
#print axioms SectorLisp.X86.print_control_name
#print axioms SectorLisp.X86.print_byte_name
#print axioms SectorLisp.X86.print_call_character_byte_frame
#print axioms SectorLisp.X86.print_name_protection_transport
#print axioms SectorLisp.X86.print_name_caller_word
