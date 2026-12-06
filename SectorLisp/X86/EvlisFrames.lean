import SectorLisp.X86.EvlisPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evlis_frames_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

private theorem evlis_first_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (evlisPrep1 st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  rw [← evlis_frames_word_two] at offset
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  have memory : (evlisPrep1 st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (loadWord st .ds (st.regs .bx+st.regs .di)) := by
    evlis_prep_simp
    try rfl
  rw [memory]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

/-- Defined atomic fields and all heap cells survive the actual saved-tail
PUSH. This representation supplies the subsequent MOV input reads. -/
theorem evlis_push_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) : EvalMemoryRep semantic (evlisPrep1 st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  refine ⟨pairlis_push_heap rep.heap layout (.memory ⟨some .bx,some .di,0,.ds⟩) 2,?_,rep.cache⟩
  refine atomic_fields_frame (after := evlisPrep1 st) rep.atomic rep.heap.ds rfl ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evlis_first_byte_frame ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- Both setup stores retain the complete heap-aware evaluator memory and BP
cache; the state-indexed MachineHeap is rebuilt at the actual call state. -/
theorem evlis_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 227)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) : EvalMemoryRep semantic (evlisPrep3 st) := by
  have execution := evlis_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := evlis_prep_frame st
  refine ⟨execution.2.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  refine atomic_fields_frame (after := evlisPrep3 st) rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.1 .ds) ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evlis_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- The lower CALL return store cannot alter the saved tail word. Its
identity is the original CDR word, independently of what head Eval does. -/
theorem evlis_prep_saved_tail {st : State} (entry : st.ip = 227) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (evlisPrep3 st) .ss (st.regs .sp-2) = loadWord st .ds (st.regs .bx+st.regs .di) := by
  have firstOffset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  rw [← evlis_frames_word_two] at firstOffset
  have secondOffset := word_decrement_toNat (st.regs .sp-2) 2 (by rw [firstOffset]; omega)
  rw [← evlis_frames_word_two] at secondOffset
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
  rw [(evlis_prep_frame st).2.2.2.2.2.2.1,evlis_prep_memory entry,
    read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]
  rfl

/-- AX is read after saving the original tail. CALL does not change AX. -/
theorem evlis_prep_head_read (st : State) :
    (evlisPrep3 st).regs .ax = loadWord (evlisPrep1 st) .ds (st.regs .di) := by
  simp [evlisPrep1,evlisPrep2,evlisPrep3,SectorLisp.X86.execute,
    readOperand,writeOperand,effectiveOffset,setReg,setIp,storeWord,setMemory,loadWord]

structure EvlisHeadPre (semantic : AssemblyLisp.EvalState) (before out : State) (items head tail : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 409
  expression : out.regs .ax = encodePtr head
  expressionBound : PtrInHeap semantic.data.next head
  items : out.regs .di = encodePtr items
  savedTail : loadWord out .ss (before.regs .sp-2) = encodePtr tail
  tailBound : PtrInHeap semantic.data.next tail
  returnWord : loadWord out .ss (out.regs .sp) = 234
  stack : out.regs .sp = before.regs .sp-2-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- The original semantic fetch supplies both actual CDR saved before Eval
and CAR read after PUSH. The stack stores cannot replace either heap field. -/
theorem evlis_head_entry {semantic : AssemblyLisp.EvalState} {st : State}
    {items head tail : Ptr} (rep : EvalMemoryRep semantic st)
    (itemsCell : AssemblyLisp.fetch semantic items = some (head,tail))
    (itemsWord : st.regs .di = encodePtr items) (bx : st.regs .bx = 2)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 227)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ArchitectureCore.Steps 3 st (evlisPrep3 st) ∧ EvlisHeadPre semantic st (evlisPrep3 st) items head tail ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → EvlisHeadPre semantic st actual items head tail) := by
  have sourceRep := evlis_push_eval_memory rep cs ss lower upper atomicBelow
  have originalWords := assembly_fetch_words rep itemsCell
  have pushedWords := assembly_fetch_words sourceRep itemsCell
  have headWord : (evlisPrep3 st).regs .ax = encodePtr head := by
    rw [evlis_prep_head_read st,itemsWord]
    exact pushedWords.2.1
  have tailWord : loadWord (evlisPrep3 st) .ss (st.regs .sp-2) = encodePtr tail := by
    rw [evlis_prep_saved_tail entry ss lower upper,bx,itemsWord,
      show (2 : Word)+encodePtr items = encodePtr items+2 from BitVec.add_comm _ _]
    exact originalWords.2.2
  have representation := evlis_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have frame := evlis_prep_frame st
  have execution := evlis_prep_execution rep.heap loaded entry cs ss lower upper
  have post : EvlisHeadPre semantic st (evlisPrep3 st) items head tail :=
    ⟨representation,execution.2.2.2.1,execution.2.2.2.2.1,headWord,pushedWords.1.1,
      frame.2.1.trans itemsWord,tailWord,originalWords.1.2,
      evlis_prep_return entry,frame.1,frame.2.2.1,frame.2.2.2.2.1,
      frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2⟩
  refine ⟨execution.2.1,post,?_⟩
  intro actual observed
  rw [execution.2.2.2.2.2 actual observed]
  exact post

/-- The exact name and NUL bytes below the stack floor survive both stores. -/
theorem evlis_prep_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (entry : st.ip = 227) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-4) : SymbolTableRep (evlisPrep3 st) names symbolEnd := by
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
  rw [(evlis_prep_frame st).2.2.2.2.2.2.1]
  apply evlis_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_push_eval_memory
#print axioms SectorLisp.X86.evlis_prep_eval_memory
#print axioms SectorLisp.X86.evlis_prep_saved_tail
#print axioms SectorLisp.X86.evlis_prep_head_read
#print axioms SectorLisp.X86.evlis_head_entry
#print axioms SectorLisp.X86.evlis_prep_symbols
