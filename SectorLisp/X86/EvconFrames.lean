import SectorLisp.X86.EvconPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evcon_first_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (evconPrep1 st).memory address = st.memory address := by
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  change write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .di) address = st.memory address
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

/-- Defined atomic fields and all heap cells survive the actual saved-clause
PUSH. This representation supplies the subsequent MOV/LODSW input reads. -/
theorem evcon_push_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) : EvalMemoryRep semantic (evconPrep1 st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  refine ⟨pairlis_push_heap rep.heap layout (.reg .di) 1,?_,rep.cache⟩
  refine atomic_fields_frame (after := evconPrep1 st) rep.atomic rep.heap.ds rfl ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evcon_first_byte_frame ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- Both setup stores retain the complete heap-aware evaluator memory and BP
cache; the state-indexed MachineHeap is rebuilt at the actual call state. -/
theorem evcon_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 390)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) : EvalMemoryRep semantic (evconPrep4 st) := by
  have execution := evcon_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := evcon_prep_frame st
  refine ⟨execution.2.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  refine atomic_fields_frame (after := evconPrep4 st) rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds) ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evcon_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- The lower CALL return store cannot alter the saved clauses word. Its
identity is the original DI value, independently of what predicate Eval does. -/
theorem evcon_prep_saved_clauses {st : State} (entry : st.ip = 390) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (evconPrep4 st) .ss (st.regs .sp-2) = st.regs .di := by
  have firstOffset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have secondOffset : (st.regs .sp-2-2).toNat = (st.regs .sp-2).toNat-2 :=
    word_decrement_toNat (st.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,firstOffset]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,secondOffset,firstOffset]
    omega
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp-2))
      (physical (st.segments .ss) (st.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega) (by rw [first]; omega)
      (by rw [first,second]; omega))
  unfold loadWord
  rw [(evcon_prep_frame st).2.2.2.2.2.2.1,evcon_prep_memory entry,
    read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]

/-- The actual test expression is read after the saved-clause PUSH. CALL
changes only the return slot and does not change the already read AX value. -/
theorem evcon_prep_predicate_read (st : State) :
    (evconPrep4 st).regs .ax = loadWord (evconPrep1 st) .ds
      (loadWord (evconPrep1 st) .ds (st.regs .di)) := by
  simp [evconPrep2,evconPrep3,evconPrep4,FullCore.execute,SectorLisp.X86.execute,lodswData,
    readOperand,writeOperand,effectiveOffset,setReg,setIp,storeWord,setMemory,loadWord,evconPrep1]

structure EvconPredicatePre (semantic : AssemblyLisp.EvalState) (before out : State) (clausesPtr test : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 409
  predicate : out.regs .ax = encodePtr test
  predicateBound : PtrInHeap semantic.data.next test
  clauses : out.regs .di = encodePtr clausesPtr
  savedClauses : loadWord out .ss (before.regs .sp-2) = encodePtr clausesPtr
  returnWord : loadWord out .ss (out.regs .sp) = 397
  stack : out.regs .sp = before.regs .sp-2-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- Both original semantic fetches are tied to real post-PUSH machine reads.
This is predicate Eval's input contract, not an assumed predicate result. -/
theorem evcon_predicate_entry {semantic : AssemblyLisp.EvalState} {st : State}
    {clauses clause rest test payload : Ptr} (rep : EvalMemoryRep semantic st)
    (clausesCell : AssemblyLisp.fetch semantic clauses = some (clause,rest))
    (clauseCell : AssemblyLisp.fetch semantic clause = some (test,payload))
    (clausesWord : st.regs .di = encodePtr clauses) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 390)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ArchitectureCore.Steps 4 st (evconPrep4 st) ∧ EvconPredicatePre semantic st (evconPrep4 st) clauses test ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → EvconPredicatePre semantic st actual clauses test) := by
  have sourceRep := evcon_push_eval_memory rep cs ss lower upper atomicBelow
  have clausesWords := assembly_fetch_words sourceRep clausesCell
  have clauseWords := assembly_fetch_words sourceRep clauseCell
  have predicate : (evconPrep4 st).regs .ax = encodePtr test := by
    rw [evcon_prep_predicate_read st,clausesWord,clausesWords.2.1]
    exact clauseWords.2.1
  have representation := evcon_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have frame := evcon_prep_frame st
  have execution := evcon_prep_execution rep.heap loaded entry cs ss lower upper
  have post : EvconPredicatePre semantic st (evconPrep4 st) clauses test :=
    ⟨representation,execution.2.2.2.1,execution.2.2.2.2.1,predicate,clauseWords.1.1,
      frame.2.1.trans clausesWord,(evcon_prep_saved_clauses entry ss lower upper).trans clausesWord,
      evcon_prep_return entry,frame.1,frame.2.2.1,frame.2.2.2.2.1,
      frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2⟩
  refine ⟨execution.2.1,post,?_⟩
  intro actual observed
  rw [execution.2.2.2.2.2 actual observed]
  exact post

/-- The exact name and NUL bytes below the stack floor survive both stores. -/
theorem evcon_prep_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (entry : st.ip = 390) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-4) : SymbolTableRep (evconPrep4 st) names symbolEnd := by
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
  rw [(evcon_prep_frame st).2.2.2.2.2.2.1]
  apply evcon_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_push_eval_memory
#print axioms SectorLisp.X86.evcon_prep_eval_memory
#print axioms SectorLisp.X86.evcon_prep_saved_clauses
#print axioms SectorLisp.X86.evcon_prep_predicate_read
#print axioms SectorLisp.X86.evcon_predicate_entry
#print axioms SectorLisp.X86.evcon_prep_symbols
