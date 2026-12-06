import SectorLisp.X86.PairlisTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem pairlis_body_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

private theorem pairlis_body_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- Decompose an observed trace at its actual instruction boundary. -/
theorem pairlis_architecture_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

private theorem pairlis_body_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- All original caller words above the first body SP survive preparation and
the first allocation. This protects the saved lambda/body pointer as well as
return words, independently of their values. -/
theorem pairlis_first_caller_word {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+1 < 8192)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat)
    (bounded : offset.toNat+1 < 32768) :
    loadWord (pairlisFirst st) .ss offset = loadWord st .ss offset := by
  have layout := pairlis_first_cons_layout rep loaded entry room bx cs ss lower upper
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := pairlis_prep_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := pairlis_prep_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  have prepared : loadWord (pairlisPrep5 st) .ss offset = loadWord st .ss offset := by
    change read16 (pairlisPrep5 st).memory (physical (st.segments .ss) offset) =
      read16 st.memory (physical (st.segments .ss) offset)
    unfold read16
    rw [first,second]
  exact (pairlis_cons_lower_word layout bounded).trans prepared

def pairlisBody (st : State) := pairlisTail3 (pairlisSecond (pairlisFirst st))

def pairlisBindingState (semantic : AssemblyLisp.EvalState) (p q environment : Ptr) :=
  AssemblyLisp.alloc (AssemblyLisp.alloc semantic p q) (.cell semantic.data.next) environment

structure PairlisBodyPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (p q ps qs environment : Ptr) : Prop where
  representation : EvalMemoryRep (pairlisBindingState semantic p q environment) out
  code : RuntimeCodeLoaded out
  entry : out.ip = 344
  parameters : out.regs .di = encodePtr ps
  arguments : out.regs .si = encodePtr qs
  newEnvironment : out.regs .dx = encodePtr (.cell (semantic.data.next+1))
  argument : out.regs .ax = encodePtr q
  stack : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset

/-- The complete nonempty body contains the real first allocation (11 steps),
second allocation (9), and loop tail (3). Source cell reads determine both
allocations and the recovered parameter/argument tails. Original caller words
and all evaluator memory representation facts remain available for induction. -/
theorem pairlis_body_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ArchitectureCore.Steps 23 st (pairlisBody st) ∧
    PairlisBodyPost semantic st (pairlisBody st) p q ps qs environment ∧
    (∀ out, ArchitectureCore.Steps 23 st out → out = pairlisBody st) := by
  have first := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry (by omega) bx cs ss lower upper atomicBelow
  have firstPost := first.2.2.1
  have firstStack : ((pairlisFirst st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [firstPost.stack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have bindingBound : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next (.cell semantic.data.next) := by
    change semantic.data.next < semantic.data.next+1
    omega
  have environmentBound' : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next environment :=
    ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1; omega) environmentBound
  have firstRoom : (AssemblyLisp.alloc semantic p q).data.next+1 < 8192 := by
    change semantic.data.next+1+1 < 8192
    omega
  have firstLower : 514 ≤ ((pairlisFirst st).regs .sp).toNat := by rw [firstStack]; omega
  have firstUpper : ((pairlisFirst st).regs .sp).toNat+1 < 32768 := by rw [firstStack]; omega
  have firstAtomic : ∀ symbol car cdr,
      (AssemblyLisp.alloc semantic p q).atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisFirst st).regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have below := atomicBelow symbol car cdr defined
    rw [firstStack]
    omega
  have second := pairlis_second_cons_execution firstPost.representation firstPost.binding
    (firstPost.environment.trans environmentWord) bindingBound environmentBound'
    firstPost.code firstPost.returned firstRoom (firstPost.bx.trans bx)
    ((congrFun firstPost.segments .cs).trans cs) ((congrFun firstPost.segments .ss).trans ss)
    firstLower firstUpper firstAtomic
  have secondPost := second.2.2.1
  have tail := pairlis_tail_steps secondPost.code secondPost.returned
  have tailResult := pairlis_tail_result (pairlisSecond (pairlisFirst st))
  have offsetBound : (st.regs .sp-2).toNat+1 < 32768 := by
    rw [pairlis_body_word_two,word_decrement_toNat (st.regs .sp) 2 (by omega)]
    omega
  have saved : loadWord (pairlisSecond (pairlisFirst st)) .ss
      ((pairlisSecond (pairlisFirst st)).regs .sp) = encodePtr ps := by
    rw [secondPost.stack,firstPost.stack]
    exact (secondPost.callerWords (st.regs .sp-2)
      (by rw [firstPost.stack]; omega) offsetBound).trans firstPost.savedTail
  have firstWords := pairlis_first_cons_arguments rep.heap parameterCell argumentCell
    parameterWord argumentWord forward cs ss lower upper
  have firstArgument : (pairlisFirst st).regs .di = encodePtr q :=
    (cons6_regs (pairlisPrep5 st) .di).trans firstWords.1
  have stack : (pairlisBody st).regs .sp = st.regs .sp := by
    unfold pairlisBody
    rw [tailResult.2.2.2.2.2.1,secondPost.stack,firstPost.stack,pairlis_body_word_two,pairlis_body_sub_add]
  have post : PairlisBodyPost semantic st (pairlisBody st) p q ps qs environment := by
    refine ⟨pairlis_tail_eval_memory secondPost.representation,tail.2.2,tail.2.1,
      tailResult.2.2.1.trans saved,
      tailResult.2.2.2.1.trans (secondPost.arguments.trans firstPost.arguments),
      tailResult.1.trans secondPost.newEnvironment,
      tailResult.2.1.trans (secondPost.argument.trans firstArgument),stack,
      tailResult.2.2.2.2.2.2.1.trans (secondPost.bx.trans firstPost.bx),
      tailResult.2.2.2.2.2.2.2.2.2.1.trans (secondPost.segments.trans firstPost.segments),
      tailResult.2.2.2.2.2.2.2.2.2.2.trans (secondPost.flags.trans firstPost.flags),?_⟩
    intro offset above bounded
    have original := pairlis_first_caller_word rep loaded entry (by omega) bx cs ss lower upper above bounded
    have middle := secondPost.callerWords offset (by rw [firstStack]; omega) bounded
    change loadWord (pairlisSecond (pairlisFirst st)) .ss offset = loadWord st .ss offset
    exact middle.trans original
  have trace : ArchitectureCore.Steps 23 st (pairlisBody st) :=
    pairlis_body_append (pairlis_body_append first.2.1 second.2.1) tail.1
  refine ⟨trace,post,?_⟩
  intro out actual
  obtain ⟨middle,actualFirst,rest⟩ := pairlis_architecture_split (n := 11) (m := 12) actual
  have sameFirst := first.2.2.2 middle actualFirst
  subst middle
  obtain ⟨afterSecond,actualSecond,actualTail⟩ := pairlis_architecture_split (n := 9) (m := 3) rest
  have sameSecond := second.2.2.2 afterSecond actualSecond
  subst afterSecond
  exact pairlis_tail_actual secondPost.code secondPost.returned actualTail

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_architecture_split
#print axioms SectorLisp.X86.pairlis_first_caller_word
#print axioms SectorLisp.X86.pairlis_body_execution
