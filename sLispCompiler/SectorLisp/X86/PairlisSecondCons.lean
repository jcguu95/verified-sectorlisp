import SectorLisp.X86.PairlisSecondPrep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem pairlis_second_full_append {n m : Nat} {st middle out : State}
    (first : FullCore.Steps n st middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ instruction (ih second)

private theorem pairlis_second_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The exact heap/frontier and actual decremented stack derive the second
Cons layout from the source state; no expected Cons post is assumed. -/
theorem pairlis_second_cons_layout {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 358) (room : semantic.data.next+1 < 8192)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ConsLayout (pairlisSecond3 st) := by
  have run := pairlis_second_execution rep.heap loaded entry cs ss lower upper
  have frame := pairlis_second_registers st
  have stack : ((pairlisSecond3 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [frame.2.2.2.2.2.1]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  exact machineHeap_cons_layout run.2.2.1 room
    ((congrFun frame.2.2.2.2.2.2.2.2.1 .cs).trans cs)
    ((congrFun frame.2.2.2.2.2.2.2.2.1 .ss).trans ss)
    (frame.2.2.2.2.2.2.2.1.trans bx) (by rw [stack]; omega) (by rw [stack]; omega)

structure PairlisSecondPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (binding environment : Ptr) : Prop where
  representation : EvalMemoryRep (AssemblyLisp.alloc semantic binding environment) out
  code : RuntimeCodeLoaded out
  returned : out.ip = 363
  newEnvironment : out.regs .ax = encodePtr (.cell semantic.data.next)
  oldEnvironment : out.regs .di = encodePtr environment
  argument : out.regs .dx = before.regs .di
  arguments : out.regs .si = before.regs .si
  stack : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset

def pairlisSecond (st : State) := cons6 (pairlisSecond3 st)

/-- Both exchange instructions, CALL and all six Cons instructions implement
allocation of (binding . environment). The actual return is 363, and every
architectural nine-step execution retains the same complete result. -/
theorem pairlis_second_cons_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {binding environment : Ptr} (rep : EvalMemoryRep semantic st)
    (bindingWord : st.regs .ax = encodePtr binding)
    (environmentWord : st.regs .dx = encodePtr environment)
    (bindingBound : PtrInHeap semantic.data.next binding)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 358)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) :
    FullCore.Steps 9 st (pairlisSecond st) ∧
    ArchitectureCore.Steps 9 st (pairlisSecond st) ∧
    PairlisSecondPost semantic st (pairlisSecond st) binding environment ∧
    (∀ out, ArchitectureCore.Steps 9 st out → out = pairlisSecond st) := by
  have prep := pairlis_second_execution rep.heap loaded entry cs ss lower upper
  have prepRep := pairlis_second_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have layout := pairlis_second_cons_layout rep loaded entry room bx cs ss lower upper
  have frame := pairlis_second_registers st
  have car := frame.1.trans bindingWord
  have cdr := frame.2.1.trans environmentWord
  have consRun := eval_cons_execution prepRep prep.2.2.2.1 prep.2.2.2.2.1 layout room
    car cdr bindingBound environmentBound
  have suffix := cons_runtime_steps prep.2.2.2.1 prep.2.2.2.2.1 (cons_space_of_layout layout)
  have full : FullCore.Steps 9 st (pairlisSecond st) :=
    pairlis_second_full_append prep.1 (FullCore.core_steps_lift suffix)
  have code := (cons_runtime_loaded prep.2.2.2.1 (cons_space_of_layout layout)).2.2.2.2.2
  have returned := consRun.2.2.2.trans (pairlis_second_cons_return entry)
  have stack : (pairlisSecond st).regs .sp = st.regs .sp := by
    unfold pairlisSecond
    rw [cons6_regs,frame.2.2.2.2.2.1,pairlis_second_sub_add]
  have post : PairlisSecondPost semantic st (pairlisSecond st) binding environment := by
    refine ⟨consRun.2.1,code,returned,consRun.2.2.1,
      (cons6_regs (pairlisSecond3 st) .di).trans cdr,
      (cons6_regs (pairlisSecond3 st) .dx).trans frame.2.2.1,
      (cons6_regs (pairlisSecond3 st) .si).trans frame.2.2.2.1,stack,
      (cons6_regs (pairlisSecond3 st) .bx).trans frame.2.2.2.2.2.2.2.1,
      frame.2.2.2.2.2.2.2.2.1,
      (cons_flags (pairlisSecond3 st)).trans frame.2.2.2.2.2.2.2.2.2,?_⟩
    intro offset above bounded
    exact (pairlis_cons_lower_word layout bounded).trans
      (pairlis_second_caller_word entry ss lower upper above bounded)
  exact ⟨full,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)),post,
    fun out actual => ArchitectureCore.full_trace_exact full actual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_second_cons_layout
#print axioms SectorLisp.X86.pairlis_second_cons_execution
