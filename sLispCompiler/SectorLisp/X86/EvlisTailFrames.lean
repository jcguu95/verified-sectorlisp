import SectorLisp.X86.EvlisTailPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evlis_tail_frame_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

/-- Both setup stores retain the complete heap-aware evaluator memory and BP
cache; the state-indexed MachineHeap is rebuilt at the actual call state. -/
theorem evlis_tail_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 234)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) : EvalMemoryRep semantic (evlisTailPrep3 st) := by
  have execution := evlis_tail_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := evlis_tail_prep_frame st
  refine ⟨execution.2.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  refine atomic_fields_frame (after := evlisTailPrep3 st) rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds) ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evlis_tail_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- The actual CALL cannot overwrite the saved head result in the higher
stack word, even though that word replaced the saved tail after POP. -/
theorem evlis_tail_prep_saved_head {st : State} (entry : st.ip = 234) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) :
    loadWord (evlisTailPrep3 st) .ss (st.regs .sp) = st.regs .ax := by
  have offset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  rw [← evlis_tail_frame_word_two] at offset
  have first : (physical (st.segments .ss) (st.regs .sp)).toNat = 31744+(st.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  have second : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp))
      (physical (st.segments .ss) (st.regs .sp-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega) (by rw [first]; omega)
      (by rw [first,second]; omega))
  unfold loadWord
  rw [(evlis_tail_prep_frame st).2.2.2.2.2.2.1,evlis_tail_prep_memory entry,
    read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]

structure EvlisTailPre (semantic : AssemblyLisp.EvalState) (before out : State) (tail headValue : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 223
  items : out.regs .di = encodePtr tail
  tailBound : PtrInHeap semantic.data.next tail
  savedHead : loadWord out .ss (before.regs .sp) = encodePtr headValue
  headBound : PtrInHeap semantic.data.next headValue
  returnWord : loadWord out .ss (out.regs .sp) = 239
  stack : out.regs .sp = before.regs .sp-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- The Evlis recursive-call input uses the actual saved tail and head result
words. Neither pointer is refetched from a post-Eval expression cell. -/
theorem evlis_tail_entry {semantic : AssemblyLisp.EvalState} {st : State} {tail headValue : Ptr}
    (rep : EvalMemoryRep semantic st) (savedTail : loadWord st .ss (st.regs .sp) = encodePtr tail)
    (headWord : st.regs .ax = encodePtr headValue)
    (tailBound : PtrInHeap semantic.data.next tail) (headBound : PtrInHeap semantic.data.next headValue)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 234)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) :
    ArchitectureCore.Steps 3 st (evlisTailPrep3 st) ∧ EvlisTailPre semantic st (evlisTailPrep3 st) tail headValue ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → EvlisTailPre semantic st actual tail headValue) := by
  have representation := evlis_tail_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have frame := evlis_tail_prep_frame st
  have execution := evlis_tail_prep_execution rep.heap loaded entry cs ss lower upper
  have post : EvlisTailPre semantic st (evlisTailPrep3 st) tail headValue :=
    ⟨representation,execution.2.2.2.1,execution.2.2.2.2.1,frame.2.1.trans savedTail,tailBound,
      (evlis_tail_prep_saved_head entry ss lower upper).trans headWord,headBound,
      evlis_tail_prep_return entry,frame.1,frame.2.2.1,frame.2.2.2.2.1,
      frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2⟩
  refine ⟨execution.2.1,post,?_⟩
  intro actual observed
  rw [execution.2.2.2.2.2 actual observed]
  exact post

/-- The exact name and NUL bytes below the stack floor survive both stores. -/
theorem evlis_tail_prep_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (entry : st.ip = 234) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-2) : SymbolTableRep (evlisTailPrep3 st) names symbolEnd := by
  intro offset name found
  have represented := table offset name found
  refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
  intro i inside
  have bound := represented.2.bound
  have tableBound := represented.1
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat = 31744+offset+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [(evlis_tail_prep_frame st).2.2.2.2.2.2.1]
  apply evlis_tail_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_tail_prep_eval_memory
#print axioms SectorLisp.X86.evlis_tail_prep_saved_head
#print axioms SectorLisp.X86.evlis_tail_entry
#print axioms SectorLisp.X86.evlis_tail_prep_symbols
