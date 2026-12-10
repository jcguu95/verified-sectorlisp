import SectorLisp.X86.InternCopyBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem intern_copy_loop_registers (count : Nat) (st : State) (reg : Reg)
    (notSi : reg ≠ .si) (notDi : reg ≠ .di) (notCx : reg ≠ .cx) :
    (repMovsbLoop count st).regs reg = st.regs reg := by
  induction count generalizing st with
  | zero => rfl
  | succ count ih =>
    change (repMovsbLoop count (setReg (movsbData st) .cx (st.regs .cx-1))).regs reg = _
    rw [ih]
    simp only [setReg,if_neg notCx,movsbData,if_neg notDi,if_neg notSi,setMemory]

theorem intern_copy_data_frame (st : State) :
    (∀ reg, reg ≠ .si → reg ≠ .di → reg ≠ .cx → (internCopy st).regs reg = st.regs reg) ∧
      (internCopy st).segments = st.segments ∧ (internCopy st).flags = st.flags := by
  rw [internCopy,execute_repMovsb]
  exact ⟨fun reg notSi notDi notCx => intern_copy_loop_registers _ st reg notSi notDi notCx,
    repMovsbData_segments st,repMovsbData_flags st⟩

/-- RuntimeCodeLoaded protects all offsets0..470, not merely instruction
counts. The actual append destination begins at471 or later. -/
theorem intern_copy_runtime_loaded {st : State} {scratch finish length : Nat}
    (loaded : RuntimeCodeLoaded st) (cs : st.segments .cs = 0x7c0)
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    (codeSeparate : 471 ≤ finish) : RuntimeCodeLoaded (internCopy st) := by
  intro i inside
  have point : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744+i := by
    rw [cs,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [(intern_copy_data_frame st).2.1]
  rw [intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .cs) (BitVec.ofNat 16 i)) (Or.inl (by rw [point]; omega))]
  exact loaded i inside

/-- Every heap byte is above the entire low symbol append interval. -/
theorem intern_copy_heap_byte {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    {point : Address} (heap : 64512 ≤ point.toNat) : (internCopy st).memory point = st.memory point :=
  intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd (Or.inr (by omega))

/-- Every protected stack word lies wholly above the appended name and NUL.
This includes the real saved CX slot and the caller at the following word. -/
theorem intern_copy_stack_word {st : State} {scratch finish length : Nat}
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (ss : st.segments .ss = 0x7c0)
    (sourceEnd : scratch+length+1 < 65536) (destinationEnd : finish+length+1 < 32768)
    {offset : Word} (separate : finish+length+1 ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (internCopy st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(intern_copy_data_frame st).2.1,first,second]

/-- A disjoint high scratch token survives the actual append. Its NUL is
included in the separation and in the frame proof. -/
theorem intern_copy_token_frame {st : State} {scratch finish : Nat} {token : List Byte}
    (rep : ScratchTokenRep st scratch token)
    (source : st.regs .si = BitVec.ofNat 16 scratch) (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (token.length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (sourceEnd : scratch+token.length+1 < 65536) (destinationEnd : finish+token.length+1 < 32768)
    (separate : finish+token.length+1 ≤ scratch) : ScratchTokenRep (internCopy st) scratch token := by
  have byteFrame : ∀ i, i ≤ token.length →
      (internCopy st).memory (physical ((internCopy st).segments .ds) (BitVec.ofNat 16 (scratch+i))) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) := by
    intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat = 31744+scratch+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [(intern_copy_data_frame st).2.1]
    exact intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd (Or.inr (by rw [point]; omega))
  exact ⟨rep.bound,rep.nonzero,fun i inside => (byteFrame i (by omega)).trans (rep.bytes i inside),
    (byteFrame token.length (Nat.le_refl _)).trans rep.terminator⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_copy_data_frame
#print axioms SectorLisp.X86.intern_copy_runtime_loaded
#print axioms SectorLisp.X86.intern_copy_heap_byte
#print axioms SectorLisp.X86.intern_copy_stack_word
#print axioms SectorLisp.X86.intern_copy_token_frame
