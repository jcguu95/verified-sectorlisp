import SectorLisp.X86.PairlisPrelude
import SectorLisp.X86.AssemblyFrame
import SectorLisp.X86.GcFootprint
import SectorLisp.X86.SymbolRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- The only stores in the prelude are the saved parameter tail and the
actual Cons return word. All source reads refer to the original DS memory. -/
theorem pairlis_prep_memory {st : State} (entry : st.ip = 348) :
    (pairlisPrep5 st).memory =
      write16 (write16 st.memory
        (physical (st.segments .ss) (st.regs .sp-2))
        (loadWord st .ds (st.regs .bx+st.regs .di)))
        (physical (st.segments .ss) (st.regs .sp-2-2)) 358 := by
  pairlis_prep_simp
  rw [entry]
  rfl

private theorem pairlis_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

private theorem pairlis_stack_offsets {st : State}
    (lower : 4 ≤ (st.regs .sp).toNat) :
    (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 ∧
    (st.regs .sp-2-2).toNat = (st.regs .sp).toNat-4 := by
  simp only [pairlis_word_two]
  have first := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have second := word_decrement_toNat (st.regs .sp-BitVec.ofNat 16 2) 2
    (by rw [first]; omega)
  refine ⟨first,?_⟩
  rw [second,first]
  omega

/-- All bytes outside the exact four-byte stack interval survive. This
includes every heap byte, every lower symbol byte, and every upper caller byte;
the proof uses the two real writes rather than an abstract unchanged heap. -/
theorem pairlis_prep_byte_frame {st : State} (entry : st.ip = 348)
    (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ p.toNat) :
    (pairlisPrep5 st).memory p = st.memory p := by
  have offsets := pairlis_stack_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat =
      31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  rw [pairlis_prep_memory entry]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-4))
    (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4))
    (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The later CALL cannot overwrite the saved parameter tail in the next
higher word. This is the actual word that POP DI must recover after both Cons
calls; its subsequent preservation by Cons follows from the heap-byte frame. -/
theorem pairlis_prep_saved_tail_word {st : State} (entry : st.ip = 348)
    (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (pairlisPrep5 st) .ss (st.regs .sp-2) =
      loadWord st .ds (st.regs .bx+st.regs .di) := by
  have offsets := pairlis_stack_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat =
      31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp-2))
      (physical (st.segments .ss) (st.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega)
      (by rw [first]; omega) (by rw [first,second]; omega))
  unfold loadWord
  rw [(pairlis_prep_register_frame st).2.2.2.2.2.2.1,pairlis_prep_memory entry]
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]
  rfl

/-- Every defined atomic field lies below the explicit stack floor. No token
length restriction or arbitrary zero-filled RAM premise is introduced. -/
theorem pairlis_prep_atomic_bytes {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (entry : st.ip = 348)
    (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    AtomicBytesFrame semantic.atomicFields st (pairlisPrep5 st) := by
  intro symbol car cdr defined distance field
  have symbolBound := (rep.atomic symbol car cdr defined).1
  have below := atomicBelow symbol car cdr defined
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
      31744+symbol+distance := by
    rw [rep.heap.ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  apply pairlis_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

/-- The concrete preparation retains the heap, raw BP cache, and all defined
atomic field bytes. Together these reconstruct the full evaluator memory
representation needed by the first actual Cons refinement. -/
theorem pairlis_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    EvalMemoryRep semantic (pairlisPrep5 st) := by
  have execution := pairlis_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := pairlis_prep_register_frame st
  refine ⟨execution.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds)
    (pairlis_prep_atomic_bytes rep entry ss lower upper atomicBelow)
  intro symbol car cdr defined
  exact (rep.atomic symbol car cdr defined).2.1


/-- The saved word is exactly the parameter cdr read from its source cell.
It retains pointer identity, rather than merely representing an equal tree. -/
theorem pairlis_prep_saved_parameter_tail {st : State} {heap : Heap} {next : Nat}
    {parameters car cdr : Ptr} (rep : MachineHeap st heap next)
    (parameterCell : Lisp.fetch heap parameters = some (car,cdr))
    (parameterWord : st.regs .di = encodePtr parameters) (bx : st.regs .bx = 2)
    (entry : st.ip = 348) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (pairlisPrep5 st) .ss (st.regs .sp-2) = encodePtr cdr := by
  have words : MachineCell st (encodePtr parameters) (encodePtr car) (encodePtr cdr) := by
    cases parameters with
    | atom symbol => cases parameterCell
    | cell address => exact rep.encoded address car cdr parameterCell
  rw [pairlis_prep_saved_tail_word entry ss lower upper,bx,parameterWord]
  simpa [BitVec.add_comm] using words.2

/-- Name-table bytes, including NUL, survive below the actual stack floor.
The table can include machine-code byte names or later reader additions; the
only separation premise is their current frontier relative to the stack. -/
theorem pairlis_prep_symbol_table {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (entry : st.ip = 348)
    (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-4) :
    SymbolTableRep (pairlisPrep5 st) names symbolEnd := by
  intro offset name found
  have represented := table offset name found
  have tableBound := represented.1
  refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
  intro i inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat =
      31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have := represented.2.bound
    omega
  rw [(pairlis_prep_register_frame st).2.2.2.2.2.2.1]
  apply pairlis_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_prep_memory
#print axioms SectorLisp.X86.pairlis_prep_byte_frame
#print axioms SectorLisp.X86.pairlis_prep_saved_tail_word
#print axioms SectorLisp.X86.pairlis_prep_atomic_bytes
#print axioms SectorLisp.X86.pairlis_prep_eval_memory
#print axioms SectorLisp.X86.pairlis_prep_saved_parameter_tail
#print axioms SectorLisp.X86.pairlis_prep_symbol_table
