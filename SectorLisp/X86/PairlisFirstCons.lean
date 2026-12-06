import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem pairlis_full_append {n m : Nat} {st middle out : State}
    (first : FullCore.Steps n st middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ instruction (ih second)

private theorem pairlis_first_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

private theorem pairlis_sub_add_cancel (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

theorem pairlis_prep_stack_nat {st : State} (lower : 4 ≤ (st.regs .sp).toNat) :
    ((pairlisPrep5 st).regs .sp).toNat = (st.regs .sp).toNat-4 := by
  rw [(pairlis_prep_register_frame st).2.1]
  simp only [pairlis_first_word_two]
  have first := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have second := word_decrement_toNat (st.regs .sp-BitVec.ofNat 16 2) 2
    (by rw [first]; omega)
  rw [second,first]
  omega

/-- The actual prelude's resulting heap/frontier and decremented stack derive
the Cons layout; the layout is not assumed for a fabricated call state. -/
theorem pairlis_first_cons_layout {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+1 < 8192)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ConsLayout (pairlisPrep5 st) := by
  have execution := pairlis_prep_execution rep.heap loaded entry cs ss lower upper
  have frame := pairlis_prep_register_frame st
  have stack := pairlis_prep_stack_nat (st := st) (by omega)
  exact machineHeap_cons_layout execution.2.1 room
    ((congrFun frame.2.2.2.2.2.2.1 .cs).trans cs)
    ((congrFun frame.2.2.2.2.2.2.1 .ss).trans ss)
    (frame.2.2.2.2.1.trans bx) (by rw [stack]; omega) (by rw [stack]; omega)

/-- Actual Cons field writes are in the upper heap, so every bounded lower
stack word survives, including the saved tail and the original caller words. -/
theorem pairlis_cons_lower_word {st : State} (layout : ConsLayout st) {offset : Word}
    (upper : offset.toNat+1 < 32768) :
    loadWord (cons6 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by
    rw [layout.ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat =
      31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have heapLower := layout.heapLower
  have first := cons_interval_frame layout
    (p := physical (st.segments .ss) offset) (Or.inl (by rw [point]; omega))
  have second := cons_interval_frame layout
    (p := physical (st.segments .ss) offset+1) (Or.inl (by rw [next]; omega))
  change read16 (cons6 st).memory (physical (st.segments .ss) offset) =
    read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

/-- Concrete representation and caller state after the first binding allocation.
The remaining argument pointer and saved parameter cdr are exact encoded words. -/
structure PairlisFirstPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (p q ps qs : Ptr) : Prop where
  representation : EvalMemoryRep (AssemblyLisp.alloc semantic p q) out
  code : RuntimeCodeLoaded out
  returned : out.ip = 358
  binding : out.regs .ax = encodePtr (.cell semantic.data.next)
  arguments : out.regs .si = encodePtr qs
  stack : out.regs .sp = before.regs .sp-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  savedTail : loadWord out .ss (before.regs .sp-2) = encodePtr ps

def pairlisFirst (st : State) := cons6 (pairlisPrep5 st)

private theorem pairlis_fetch_bounds {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    PtrInHeap next car ∧ PtrInHeap next cdr := by
  cases pointer with
  | atom symbol => cases cell
  | cell address => exact rep.children address car cdr cell

/-- The real first binding allocation takes all five preparation instructions
and all six Cons instructions. Every architectural trace of this length has
the same output; the semantic heap extension comes from actual field stores. -/
theorem pairlis_first_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 348)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    FullCore.Steps 11 st (pairlisFirst st) ∧
    ArchitectureCore.Steps 11 st (pairlisFirst st) ∧
    PairlisFirstPost semantic st (pairlisFirst st) p q ps qs ∧
    (∀ out, ArchitectureCore.Steps 11 st out → out = pairlisFirst st) := by
  have prep := pairlis_prep_execution rep.heap loaded entry cs ss lower upper
  have prepRep := pairlis_prep_eval_memory rep loaded entry cs ss lower upper atomicBelow
  have layout := pairlis_first_cons_layout rep loaded entry room bx cs ss lower upper
  have words := pairlis_first_cons_arguments rep.heap parameterCell argumentCell
    parameterWord argumentWord forward cs ss lower upper
  have pBounds := pairlis_fetch_bounds rep.heap parameterCell
  have qBounds := pairlis_fetch_bounds rep.heap argumentCell
  have consRun := eval_cons_execution prepRep prep.2.2.1 prep.2.2.2 layout room
    words.2.1 words.1 pBounds.1 qBounds.1
  have suffix := cons_runtime_steps prep.2.2.1 prep.2.2.2 (cons_space_of_layout layout)
  have full : FullCore.Steps 11 st (pairlisFirst st) :=
    pairlis_full_append prep.1 (FullCore.core_steps_lift suffix)
  have outputCode := (cons_runtime_loaded prep.2.2.1 (cons_space_of_layout layout)).2.2.2.2.2
  have frame := pairlis_prep_register_frame st
  have saved := pairlis_prep_saved_parameter_tail rep.heap parameterCell parameterWord bx
    entry ss lower upper
  have savedBound : (st.regs .sp-2).toNat+1 < 32768 := by
    rw [pairlis_first_word_two,word_decrement_toNat (st.regs .sp) 2 (by omega)]
    omega
  have returned : (pairlisFirst st).ip = 358 :=
    consRun.2.2.2.trans (pairlis_first_cons_return entry)
  have stack : (pairlisFirst st).regs .sp = st.regs .sp-2 := by
    unfold pairlisFirst
    rw [cons6_regs,frame.2.1]
    simp only [pairlis_first_word_two]
    exact pairlis_sub_add_cancel _ _
  have post : PairlisFirstPost semantic st (pairlisFirst st) p q ps qs :=
    ⟨consRun.2.1,outputCode,returned,consRun.2.2.1,
      (cons6_regs (pairlisPrep5 st) .si).trans words.2.2,stack,
      (cons6_regs (pairlisPrep5 st) .dx).trans frame.2.2.2.1,
      (cons6_regs (pairlisPrep5 st) .bx).trans frame.2.2.2.2.1,
      frame.2.2.2.2.2.2.1,(cons_flags (pairlisPrep5 st)).trans frame.2.2.2.2.2.2.2,
      (pairlis_cons_lower_word layout savedBound).trans saved⟩
  exact ⟨full,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)),post,
    fun out actual => ArchitectureCore.full_trace_exact full actual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_prep_stack_nat
#print axioms SectorLisp.X86.pairlis_first_cons_layout
#print axioms SectorLisp.X86.pairlis_cons_lower_word
#print axioms SectorLisp.X86.pairlis_first_execution
