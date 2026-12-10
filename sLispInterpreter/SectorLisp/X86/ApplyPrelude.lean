import SectorLisp.X86.ApplyDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem apply_prelude_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

private theorem apply_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

def applyAnonymousPrefix (auxiliary : Bool) (st : State) := applyLambda4 (applyDispatch auxiliary st)

/-- The lambda PUSH is below every original caller word. Both actual bytes
of each such word survive, independently of its saved value. -/
theorem apply_anonymous_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (auxiliary : Bool) {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat)
    (bounded : offset.toNat+1 < 32768) :
    loadWord (applyAnonymousPrefix auxiliary st) .ss offset = loadWord st .ss offset := by
  have frame := apply_dispatch_frame auxiliary st
  have sourceSs := (congrFun frame.segments .ss).trans ss
  have sourceLower : 518 ≤ ((applyDispatch auxiliary st).regs .sp).toNat := by rw [frame.registers]; exact lower
  have sourceUpper : ((applyDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [frame.registers]; exact upper
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := apply_lambda_byte_frame sourceSs sourceLower sourceUpper
    (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [frame.registers,point]; omega))
  have second := apply_lambda_byte_frame sourceSs sourceLower sourceUpper
    (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [frame.registers,next]; omega))
  unfold loadWord read16 applyAnonymousPrefix
  rw [(apply_lambda_frame (applyDispatch auxiliary st)).2.2.2.2.2.2.1,frame.segments,
    first,second,frame.memory]

structure ApplyAnonymousPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (functionTail parametersPtr : Ptr) (names : SymbolNames) (symbolEnd : Nat) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 344
  parameters : out.regs .di = encodePtr parametersPtr
  parametersBound : PtrInHeap semantic.data.next parametersPtr
  savedTail : loadWord out .ss (out.regs .sp) = encodePtr functionTail
  stack : out.regs .sp = before.regs .sp-2
  arguments : out.regs .si = before.regs .si
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  symbols : SymbolTableRep out names symbolEnd
  stackOrder : (out.regs .sp).toNat ≤ (before.regs .sp).toNat
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset

/-- TEST/JNS and the four actual lambda instructions produce the typed Pairlis
entry. The TEST auxiliary flag is arbitrary, and source representation and
stack/name separation derive every intermediate contract. -/
theorem apply_anonymous_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {tag functionTail parameters savedBodyTail : Ptr}
    (rep : EvalMemoryRep semantic st)
    (functionCell : AssemblyLisp.fetch semantic (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic functionTail = some (parameters,savedBodyTail))
    (functionWord : st.regs .ax = encodePtr (.cell address)) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 334) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-6) {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (separate : symbolEnd ≤ (st.regs .sp).toNat-6) (auxiliary : Bool) :
    ArchitectureCore.Steps 6 st (applyAnonymousPrefix auxiliary st) ∧
    ApplyAnonymousPost semantic st (applyAnonymousPrefix auxiliary st) functionTail parameters names symbolEnd ∧
    (∀ actual, ArchitectureCore.Steps 4 (applyDispatch auxiliary st) actual →
      actual = applyAnonymousPrefix auxiliary st) := by
  have frame := apply_dispatch_frame auxiliary st
  have sourceRep := pairlis_control_eval_memory rep frame
  have sourceCode : RuntimeCodeLoaded (applyDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceEntry := apply_cell_dispatch rep.heap functionCell functionWord entry auxiliary
  have sourceLower : 518 ≤ ((applyDispatch auxiliary st).regs .sp).toNat := by rw [frame.registers]; exact lower
  have sourceUpper : ((applyDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [frame.registers]; exact upper
  have sourceAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((applyDispatch auxiliary st).regs .sp).toNat-6 := by rw [frame.registers]; exact atomicBelow
  have sourceSeparate : symbolEnd ≤ ((applyDispatch auxiliary st).regs .sp).toNat-6 := by
    rw [frame.registers]; exact separate
  have sourceTable : SymbolTableRep (applyDispatch auxiliary st) names symbolEnd := by
    intro offset name found
    have represented := table offset name found
    refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
    intro i inside
    rw [frame.segments,frame.memory]
  have lambda := apply_lambda_typed_execution sourceRep functionCell tailCell
    ((congrFun frame.registers .ax).trans functionWord) sourceCode sourceEntry
    ((congrFun frame.registers .bx).trans bx) ((congrFun frame.segments .cs).trans cs)
    ((congrFun frame.segments .ss).trans ss) sourceLower sourceUpper sourceAtomic
  have exactSuffix := apply_lambda_execution sourceRep.heap sourceCode sourceEntry
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss) sourceLower sourceUpper
  have namesPost := apply_lambda_symbols sourceTable sourceRep.heap.ds
    ((congrFun frame.segments .ss).trans ss) sourceLower sourceUpper sourceSeparate
  have post := lambda.2.1
  refine ⟨apply_append (apply_dispatch_steps loaded entry auxiliary) lambda.1,?_,exactSuffix.2.2.2.2.2⟩
  refine ⟨post.representation,post.code,post.entry,post.parameters,post.parametersBound,post.savedTail,
    ?_,post.arguments.trans (congrFun frame.registers .si),post.environment.trans (congrFun frame.registers .dx),
    post.bx.trans (congrFun frame.registers .bx),post.segments.trans frame.segments,
    ?_,?_,?_,namesPost,?_,?_⟩
  · unfold applyAnonymousPrefix
    rw [post.stack,frame.registers]
  · exact (congrArg (fun flags => flags.direction) post.flags).trans frame.direction
  · exact (congrArg (fun flags => flags.interrupt) post.flags).trans frame.interrupt
  · exact (congrArg (fun flags => flags.trap) post.flags).trans frame.trap
  · unfold applyAnonymousPrefix
    rw [post.stack,frame.registers,apply_prelude_word_two,word_decrement_toNat (st.regs .sp) 2 (by omega)]
    omega
  · intro offset above bounded
    exact apply_anonymous_caller_word ss lower upper auxiliary above bounded

/-- Every observed six-step prefix has an admitted TEST choice and the full
Pairlis-entry post, independently of any selected witness execution. -/
theorem apply_anonymous_actual {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {tag functionTail parameters savedBodyTail : Ptr}
    (rep : EvalMemoryRep semantic st)
    (functionCell : AssemblyLisp.fetch semantic (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic functionTail = some (parameters,savedBodyTail))
    (functionWord : st.regs .ax = encodePtr (.cell address)) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 334) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-6) {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (separate : symbolEnd ≤ (st.regs .sp).toNat-6) {out : State} (actual : ArchitectureCore.Steps 6 st out) :
    ∃ auxiliary, out = applyAnonymousPrefix auxiliary st ∧
      ApplyAnonymousPost semantic st out functionTail parameters names symbolEnd := by
  obtain ⟨middle,first,suffix⟩ := pairlis_architecture_split (n := 2) (m := 4) actual
  obtain ⟨auxiliary,equal⟩ := apply_dispatch_actual loaded entry first
  subst middle
  have refinement := apply_anonymous_execution rep functionCell tailCell functionWord loaded entry bx cs ss
    lower upper atomicBelow table separate auxiliary
  have same := refinement.2.2 out suffix
  refine ⟨auxiliary,same,?_⟩
  rw [same]
  exact refinement.2.1

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_anonymous_execution
#print axioms SectorLisp.X86.apply_anonymous_actual

#print axioms SectorLisp.X86.apply_anonymous_caller_word
