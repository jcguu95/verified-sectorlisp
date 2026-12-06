import SectorLisp.X86.EvalApplicationPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem application_frame_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

/-- All four setup stores retain the complete heap-aware evaluator memory and BP
cache; the state-indexed MachineHeap is rebuilt at the actual call state. -/
theorem eval_application_prep_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 429)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-8) : EvalMemoryRep semantic (evalApplicationPrep4 st) := by
  have execution := eval_application_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := eval_application_prep_frame st
  refine ⟨execution.2.2.1,?_,frame.2.2.2.2.2.1.trans rep.cache⟩
  refine atomic_fields_frame (after := evalApplicationPrep4 st) rep.atomic rep.heap.ds
    (congrFun frame.2.2.2.2.2.2.1 .ds) ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply eval_application_prep_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

/-- The actual saved environment word survives every later lower store. -/
theorem eval_application_saved_environment {st : State} (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (evalApplicationPrep4 st) .ss (st.regs .sp-2) = st.regs .dx := by
  have offset1 := application_frame_decrement (st.regs .sp) (by omega)
  have offset2 := application_frame_decrement (st.regs .sp-2) (by rw [offset1]; omega)
  have offset3 := application_frame_decrement (st.regs .sp-2-2) (by rw [offset2,offset1]; omega)
  have offset4 := application_frame_decrement (st.regs .sp-2-2-2) (by rw [offset3,offset2,offset1]; omega)
  have point2 : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset1]
  have point4 : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offset2,offset1]
    omega
  have point6 : (physical (st.segments .ss) (st.regs .sp-2-2-2)).toNat = 31744+((st.regs .sp).toNat-6) := by
    rw [ss,physical_boot_toNat,offset3,offset2,offset1]
    omega
  have point8 : (physical (st.segments .ss) (st.regs .sp-2-2-2-2)).toNat = 31744+((st.regs .sp).toNat-8) := by
    rw [ss,physical_boot_toNat,offset4,offset3,offset2,offset1]
    omega
  have apart4 : WordApart (physical (st.segments .ss) (st.regs .sp-2)) (physical (st.segments .ss) (st.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point4]; omega) (by rw [point2]; omega)
      (by rw [point4,point2]; omega))
  have apart6 : WordApart (physical (st.segments .ss) (st.regs .sp-2)) (physical (st.segments .ss) (st.regs .sp-2-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point6]; omega) (by rw [point2]; omega)
      (by rw [point6,point2]; omega))
  have apart8 : WordApart (physical (st.segments .ss) (st.regs .sp-2)) (physical (st.segments .ss) (st.regs .sp-2-2-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point8]; omega) (by rw [point2]; omega)
      (by rw [point8,point2]; omega))
  unfold loadWord
  rw [(eval_application_prep_frame st).2.2.2.2.2.2.1,eval_application_prep_memory entry,
    read16_frame apart8.1 apart8.2.1 apart8.2.2.1 apart8.2.2.2,
    read16_frame apart6.1 apart6.2.1 apart6.2.2.1 apart6.2.2.2,
    read16_frame apart4.1 apart4.2.1 apart4.2.2.1 apart4.2.2.2,
    write16_at]

/-- The actual saved mark word survives every later lower store. -/
theorem eval_application_saved_mark {st : State} (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (evalApplicationPrep4 st) .ss (st.regs .sp-2-2) = st.regs .cx := by
  have offset1 := application_frame_decrement (st.regs .sp) (by omega)
  have offset2 := application_frame_decrement (st.regs .sp-2) (by rw [offset1]; omega)
  have offset3 := application_frame_decrement (st.regs .sp-2-2) (by rw [offset2,offset1]; omega)
  have offset4 := application_frame_decrement (st.regs .sp-2-2-2) (by rw [offset3,offset2,offset1]; omega)
  have point4 : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offset2,offset1]
    omega
  have point6 : (physical (st.segments .ss) (st.regs .sp-2-2-2)).toNat = 31744+((st.regs .sp).toNat-6) := by
    rw [ss,physical_boot_toNat,offset3,offset2,offset1]
    omega
  have point8 : (physical (st.segments .ss) (st.regs .sp-2-2-2-2)).toNat = 31744+((st.regs .sp).toNat-8) := by
    rw [ss,physical_boot_toNat,offset4,offset3,offset2,offset1]
    omega
  have apart6 : WordApart (physical (st.segments .ss) (st.regs .sp-2-2)) (physical (st.segments .ss) (st.regs .sp-2-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point6]; omega) (by rw [point4]; omega)
      (by rw [point6,point4]; omega))
  have apart8 : WordApart (physical (st.segments .ss) (st.regs .sp-2-2)) (physical (st.segments .ss) (st.regs .sp-2-2-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point8]; omega) (by rw [point4]; omega)
      (by rw [point8,point4]; omega))
  unfold loadWord
  rw [(eval_application_prep_frame st).2.2.2.2.2.2.1,eval_application_prep_memory entry,
    read16_frame apart8.1 apart8.2.1 apart8.2.2.1 apart8.2.2.2,
    read16_frame apart6.1 apart6.2.1 apart6.2.2.1 apart6.2.2.2,
    write16_at]

/-- The actual saved function word survives every later lower store. -/
theorem eval_application_saved_function {st : State} (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (evalApplicationPrep4 st) .ss (st.regs .sp-2-2-2) = st.regs .ax := by
  have offset1 := application_frame_decrement (st.regs .sp) (by omega)
  have offset2 := application_frame_decrement (st.regs .sp-2) (by rw [offset1]; omega)
  have offset3 := application_frame_decrement (st.regs .sp-2-2) (by rw [offset2,offset1]; omega)
  have offset4 := application_frame_decrement (st.regs .sp-2-2-2) (by rw [offset3,offset2,offset1]; omega)
  have point6 : (physical (st.segments .ss) (st.regs .sp-2-2-2)).toNat = 31744+((st.regs .sp).toNat-6) := by
    rw [ss,physical_boot_toNat,offset3,offset2,offset1]
    omega
  have point8 : (physical (st.segments .ss) (st.regs .sp-2-2-2-2)).toNat = 31744+((st.regs .sp).toNat-8) := by
    rw [ss,physical_boot_toNat,offset4,offset3,offset2,offset1]
    omega
  have apart8 : WordApart (physical (st.segments .ss) (st.regs .sp-2-2-2)) (physical (st.segments .ss) (st.regs .sp-2-2-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [point8]; omega) (by rw [point6]; omega)
      (by rw [point8,point6]; omega))
  unfold loadWord
  rw [(eval_application_prep_frame st).2.2.2.2.2.2.1,eval_application_prep_memory entry,
    read16_frame apart8.1 apart8.2.1 apart8.2.2.1 apart8.2.2.2,
    write16_at]

structure EvalApplicationEvlisPre (semantic : AssemblyLisp.EvalState) (before out : State)
    (function argumentsPtr environment : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 223
  arguments : out.regs .di = encodePtr argumentsPtr
  argumentsBound : PtrInHeap semantic.data.next argumentsPtr
  functionBound : PtrInHeap semantic.data.next function
  environmentBound : PtrInHeap semantic.data.next environment
  savedFunction : loadWord out .ss (before.regs .sp-2-2-2) = encodePtr function
  savedMark : loadWord out .ss (before.regs .sp-2-2) = encodeCell semantic.data.next
  savedEnvironment : loadWord out .ss (before.regs .sp-2) = encodePtr environment
  returnWord : loadWord out .ss (out.regs .sp) = 435
  stack : out.regs .sp = before.regs .sp-2-2-2-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- The three saved words and actual Evlis call state are derived from four
real stores. This is the callee's typed input, not a desired Evlis result. -/
theorem eval_application_evlis_entry {semantic : AssemblyLisp.EvalState} {st : State}
    {function arguments environment : Ptr} (rep : EvalMemoryRep semantic st)
    (functionWord : st.regs .ax = encodePtr function) (argumentWord : st.regs .di = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (functionBound : PtrInHeap semantic.data.next function) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 429)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-8) :
    ArchitectureCore.Steps 4 st (evalApplicationPrep4 st) ∧
      EvalApplicationEvlisPre semantic st (evalApplicationPrep4 st) function arguments environment ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual →
        EvalApplicationEvlisPre semantic st actual function arguments environment) := by
  have repOut := eval_application_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have frame := eval_application_prep_frame st
  have execution := eval_application_prep_execution rep.heap loaded entry cs ss lower upper
  have post : EvalApplicationEvlisPre semantic st (evalApplicationPrep4 st) function arguments environment :=
    ⟨repOut,execution.2.2.2.1,execution.2.2.2.2.1,frame.2.1.trans argumentWord,argumentBound,
      functionBound,environmentBound,(eval_application_saved_function entry ss lower upper).trans functionWord,
      (eval_application_saved_mark entry ss lower upper).trans rep.heap.frontier,
      (eval_application_saved_environment entry ss lower upper).trans environmentWord,
      eval_application_prep_return entry,frame.1,frame.2.2.1,frame.2.2.2.2.1,
      frame.2.2.2.2.2.2.1,frame.2.2.2.2.2.2.2⟩
  refine ⟨execution.2.1,post,?_⟩
  intro actual observed
  rw [execution.2.2.2.2.2 actual observed]
  exact post

/-- The exact name and NUL bytes below the stack floor survive all four stores. -/
theorem eval_application_prep_symbols {st : State} {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (ds : st.segments .ds = 0x7c0)
    (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (separate : symbolEnd ≤ (st.regs .sp).toNat-8) : SymbolTableRep (evalApplicationPrep4 st) names symbolEnd := by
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
  rw [(eval_application_prep_frame st).2.2.2.2.2.2.1]
  apply eval_application_prep_byte_frame entry ss lower upper
  exact Or.inl (by rw [point]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_prep_eval_memory
#print axioms SectorLisp.X86.eval_application_saved_environment
#print axioms SectorLisp.X86.eval_application_saved_mark
#print axioms SectorLisp.X86.eval_application_saved_function
#print axioms SectorLisp.X86.eval_application_evlis_entry
#print axioms SectorLisp.X86.eval_application_prep_symbols
