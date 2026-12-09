import SectorLisp.X86.PairlisRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Bytes outside the shared four-byte stack scratch interval and the new
contiguous heap interval. The bounds are physical addresses, not a logical
heap-only frame; names, code, caller bytes and other RAM all use this relation. -/
def PairlisByteOutside (before : State) (oldNext newNext : Nat) (p : Address) : Prop :=
  (p.toNat < 31744+((before.regs .sp).toNat-4) ∨ 31744+(before.regs .sp).toNat ≤ p.toNat) ∧
  (p.toNat < 64512+4*oldNext ∨ 64512+4*newNext ≤ p.toNat)

/-- The complete nonempty body changes only four distinct stack bytes and
eight new heap bytes. The two CALLs reuse the same return slot; both Cons
footprints and both stack stores are derived from the actual actions. -/
theorem pairlis_body_byte_frame {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 348)
    (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) {address : Address}
    (outside : PairlisByteOutside st semantic.data.next (semantic.data.next+2) address) :
    (pairlisBody st).memory address = st.memory address := by
  have first := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry (by omega) bx cs ss lower upper atomicBelow
  have firstPost := first.2.2.1
  have firstLayout := pairlis_first_cons_layout rep loaded entry (by omega) bx cs ss lower upper
  have firstStack : ((pairlisFirst st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [firstPost.stack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have firstRoom : (AssemblyLisp.alloc semantic p q).data.next+1 < 8192 := by
    change semantic.data.next+1+1 < 8192
    omega
  have firstLower : 514 ≤ ((pairlisFirst st).regs .sp).toNat := by rw [firstStack]; omega
  have firstUpper : ((pairlisFirst st).regs .sp).toNat+1 < 32768 := by rw [firstStack]; omega
  have firstSs := (congrFun firstPost.segments .ss).trans ss
  have secondLayout := pairlis_second_cons_layout firstPost.representation firstPost.code firstPost.returned
    firstRoom (firstPost.bx.trans bx) ((congrFun firstPost.segments .cs).trans cs)
    firstSs firstLower firstUpper
  have firstFrontier : ((pairlisPrep5 st).regs .cx).toNat = 32768+4*semantic.data.next := by
    rw [(pairlis_prep_register_frame st).2.2.1,rep.heap.frontier,encodeCell_toNat rep.heap.capacity]
  have secondFrontier : ((pairlisSecond3 (pairlisFirst st)).regs .cx).toNat =
      32768+4*(semantic.data.next+1) := by
    rw [(pairlis_second_registers (pairlisFirst st)).2.2.2.2.1,
      firstPost.representation.heap.frontier,encodeCell_toNat firstPost.representation.heap.capacity]
    rfl
  have firstHeapOutside : address.toNat < 31744+((pairlisPrep5 st).regs .cx).toNat ∨
      31744+((pairlisPrep5 st).regs .cx).toNat+4 ≤ address.toNat := by
    rw [firstFrontier]
    rcases outside.2 with below | above
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have secondHeapOutside : address.toNat < 31744+((pairlisSecond3 (pairlisFirst st)).regs .cx).toNat ∨
      31744+((pairlisSecond3 (pairlisFirst st)).regs .cx).toNat+4 ≤ address.toNat := by
    rw [secondFrontier]
    rcases outside.2 with below | above
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have secondStackOutside : address.toNat < 31744+(((pairlisFirst st).regs .sp).toNat-2) ∨
      31744+((pairlisFirst st).regs .sp).toNat ≤ address.toNat := by
    rw [firstStack]
    rcases outside.1 with below | above
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have prepared := pairlis_prep_byte_frame entry ss lower upper outside.1
  have allocated := cons_interval_frame firstLayout firstHeapOutside
  have preparedSecond := pairlis_second_byte_frame firstPost.returned firstSs firstLower firstUpper secondStackOutside
  have allocatedSecond := cons_interval_frame secondLayout secondHeapOutside
  change (cons6 (pairlisSecond3 (pairlisFirst st))).memory address = st.memory address
  rw [allocatedSecond,preparedSecond]
  unfold pairlisFirst
  rw [allocated,prepared]

/-- The actual TEST/JZ dispatch changes no bytes and the source SP/frontier
are retained. Thus the complete 25-step iteration has the same exact footprint
for every admitted AF variant. -/
theorem pairlis_iteration_byte_frame {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 344)
    (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (auxiliary : Bool) {address : Address}
    (outside : PairlisByteOutside st semantic.data.next (semantic.data.next+2) address) :
    (pairlisIteration auxiliary st).memory address = st.memory address := by
  have frame := pairlis_dispatch_frame auxiliary st
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have sourceEntry := pairlis_nonempty_dispatch_ip entry nonzero auxiliary
  have sourceRep := pairlis_control_eval_memory rep frame
  have sourceCode : RuntimeCodeLoaded (pairlisDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceLower : 516 ≤ ((pairlisDispatch auxiliary st).regs .sp).toNat := by rw [frame.registers]; exact lower
  have sourceUpper : ((pairlisDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [frame.registers]; exact upper
  have sourceAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisDispatch auxiliary st).regs .sp).toNat-4 := by rw [frame.registers]; exact atomicBelow
  have sourceOutside : PairlisByteOutside (pairlisDispatch auxiliary st)
      semantic.data.next (semantic.data.next+2) address := by
    simpa [PairlisByteOutside,frame.registers] using outside
  have body := pairlis_body_byte_frame sourceRep parameterCell argumentCell
    ((congrFun frame.registers .di).trans parameterWord)
    ((congrFun frame.registers .si).trans argumentWord) (frame.direction.trans forward)
    sourceCode sourceEntry room ((congrFun frame.registers .bx).trans bx)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    sourceLower sourceUpper sourceAtomic sourceOutside
  exact body.trans (congrFun frame.memory address)

/-- A complete physical byte frame transports every represented name and NUL.
The frontier is kept below the real stack floor, independently of token length
or the spelling of builtin/machine-byte names. -/
theorem pairlis_bytes_symbol_table {before out : State} {names : SymbolNames}
    {symbolEnd oldNext newNext : Nat} (table : SymbolTableRep before names symbolEnd)
    (ds : before.segments .ds = 0x7c0) (segments : out.segments = before.segments)
    (separate : symbolEnd ≤ (before.regs .sp).toNat-4)
    (frame : ∀ address, PairlisByteOutside before oldNext newNext address →
      out.memory address = before.memory address) : SymbolTableRep out names symbolEnd := by
  intro offset name found
  have represented := table offset name found
  have tableBound := represented.1
  refine ⟨tableBound,symbolName_frame represented.2 ?_⟩
  intro i inside
  have nameBound := represented.2.bound
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat =
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [segments]
  apply frame
  constructor
  · exact Or.inl (by rw [point]; omega)
  · exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_body_byte_frame
#print axioms SectorLisp.X86.pairlis_iteration_byte_frame
#print axioms SectorLisp.X86.pairlis_bytes_symbol_table
