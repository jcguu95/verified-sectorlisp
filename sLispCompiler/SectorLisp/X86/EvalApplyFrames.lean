import SectorLisp.X86.EvalApplyPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- The only store replaces the consumed function slot with return440. -/
theorem eval_apply_prep_byte_frame {st : State} (entry : st.ip = 435) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    {address : Address} (outside : address.toNat < 31744+(st.regs .sp).toNat ∨
      31744+(st.regs .sp).toNat+2 ≤ address.toNat) :
    (evalApplyPrep3 st).memory address = st.memory address := by
  have point : (physical (st.segments .ss) (st.regs .sp)).toNat = 31744+(st.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  rw [eval_apply_prep_memory entry]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp))
    (lower := 31744+(st.regs .sp).toNat) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

/-- All higher caller words survive the real CALL, including mark and env. -/
theorem eval_apply_prep_caller_word {st : State} (entry : st.ip = 435) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat+2 ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (evalApplyPrep3 st) .ss offset = loadWord st .ss offset := by
  rcases eval_apply_prep_frame st with ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := eval_apply_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := eval_apply_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [segments,first,second]

/-- The real CALL retains current heap, atomic fields and raw BP cache. -/
theorem eval_apply_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 435)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat) : EvalMemoryRep semantic (evalApplyPrep3 st) := by
  have run := eval_apply_prep_execution rep.heap loaded entry cs ss lower upper
  rcases eval_apply_prep_frame st with ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩
  refine ⟨run.2.2.1,?_,bp.trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun segments .ds)
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply eval_apply_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- The actual saved function slot becomes Apply's return440 slot. -/
theorem eval_apply_prep_return {st : State} (entry : st.ip = 435) :
    loadWord (evalApplyPrep3 st) .ss ((evalApplyPrep3 st).regs .sp) = 440 := by
  rcases eval_apply_prep_frame st with ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩
  unfold loadWord
  rw [sp,segments,eval_apply_prep_memory entry,write16_at]

structure EvalApplyPre (semantic : AssemblyLisp.EvalState) (before out : State)
    (function values environment : Ptr) (mark : Nat) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  valuesWord : out.regs .si = encodePtr values
  valuesBound : PtrInHeap semantic.data.next values
  environmentWord : out.regs .dx = encodePtr environment
  environmentBound : PtrInHeap semantic.data.next environment
  savedMark : loadWord out .ss (out.regs .sp+2) = encodeCell mark
  savedEnvironment : loadWord out .ss (out.regs .sp+4) = encodePtr environment
  returnWord : loadWord out .ss (out.regs .sp) = 440
  stack : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- Typed Apply arguments and retained caller slots come from actual POP,
XCHG and CALL. No Apply or GC result is a premise of this input theorem. -/
theorem eval_apply_entry {semantic : AssemblyLisp.EvalState} {st : State}
    {function values environment : Ptr} {mark : Nat} (rep : EvalMemoryRep semantic st)
    (savedFunction : loadWord st .ss (st.regs .sp) = encodePtr function)
    (valuesWord : st.regs .ax = encodePtr values) (environmentWord : st.regs .dx = encodePtr environment)
    (functionBound : PtrInHeap semantic.data.next function) (valuesBound : PtrInHeap semantic.data.next values)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (savedMark : loadWord st .ss (st.regs .sp+2) = encodeCell mark)
    (savedEnvironment : loadWord st .ss (st.regs .sp+4) = encodePtr environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 435)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+5 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat) :
    ArchitectureCore.Steps 3 st (evalApplyPrep3 st) ∧
      EvalApplyPre semantic st (evalApplyPrep3 st) function values environment mark ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → EvalApplyPre semantic st actual function values environment mark) := by
  have run := eval_apply_prep_execution rep.heap loaded entry cs ss lower (by omega)
  have repOut := eval_apply_prep_eval_memory rep loaded entry cs ss lower (by omega) atomicBelow
  rcases eval_apply_prep_frame st with ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩
  have markNat : (st.regs .sp+2).toNat = (st.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have bound := (st.regs .sp).isLt
    omega
  have envNat : (st.regs .sp+4).toNat = (st.regs .sp).toNat+4 := by
    simp only [BitVec.toNat_add,show (4 : Word).toNat=4 from by decide]
    have bound := (st.regs .sp).isLt
    omega
  have markWord : loadWord (evalApplyPrep3 st) .ss ((evalApplyPrep3 st).regs .sp+2) = encodeCell mark := by
    rw [sp]
    exact (eval_apply_prep_caller_word entry ss lower (by omega)
      (offset := st.regs .sp+2) (by rw [markNat]; omega) (by rw [markNat]; omega)).trans savedMark
  have envWord : loadWord (evalApplyPrep3 st) .ss ((evalApplyPrep3 st).regs .sp+4) = encodePtr environment := by
    rw [sp]
    exact (eval_apply_prep_caller_word entry ss lower (by omega)
      (offset := st.regs .sp+4) (by rw [envNat]; omega) (by rw [envNat]; omega)).trans savedEnvironment
  have post : EvalApplyPre semantic st (evalApplyPrep3 st) function values environment mark :=
    ⟨repOut,run.2.2.2.1,run.2.2.2.2.1,ax.trans savedFunction,functionBound,si.trans valuesWord,valuesBound,
      dx.trans environmentWord,environmentBound,markWord,envWord,eval_apply_prep_return entry,sp,bx,segments,flags⟩
  refine ⟨run.2.1,post,?_⟩
  intro actual observed
  rw [run.2.2.2.2.2 actual observed]
  exact post

/-- Current symbol names and their NUL bytes survive the one real store. -/
theorem eval_apply_prep_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (entry : st.ip = 435) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat) : SymbolTableRep (evalApplyPrep3 st) names symbolEnd := by
  rcases eval_apply_prep_frame st with ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩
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
  rw [segments]
  apply eval_apply_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_apply_prep_byte_frame
#print axioms SectorLisp.X86.eval_apply_prep_caller_word
#print axioms SectorLisp.X86.eval_apply_prep_eval_memory
#print axioms SectorLisp.X86.eval_apply_prep_return
#print axioms SectorLisp.X86.eval_apply_entry
#print axioms SectorLisp.X86.eval_apply_prep_symbols
