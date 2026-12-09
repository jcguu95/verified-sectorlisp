import SectorLisp.X86.ApplyPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem apply_body_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem apply_body_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

def ApplyBodyEntryPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (data : Lisp.State) (functionTail parameters environment bodyTail body : Ptr)
    (names : SymbolNames) (symbolEnd : Nat) : Prop :=
  ∃ start : State, ApplyAnonymousPost semantic before start functionTail parameters names symbolEnd ∧
    PairlisBodyEntryPost semantic start out data environment bodyTail body names symbolEnd

/-- The saved lambda word is consumed and the original SP is restored when
the real machine reaches body Eval. These conclusions follow from the actual
prefix/Pairlis/POP posts, not from an assumed evaluator body result. -/
theorem apply_body_entry_contract {semantic : AssemblyLisp.EvalState} {before out : State}
    {data : Lisp.State} {functionTail parameters environment bodyTail body : Ptr}
    {names : SymbolNames} {symbolEnd : Nat}
    (post : ApplyBodyEntryPost semantic before out data functionTail parameters environment bodyTail body names symbolEnd) :
    EvalMemoryRep (pairlisFinalState semantic data) out ∧ RuntimeCodeLoaded out ∧
    out.ip = 409 ∧ out.regs .ax = encodePtr body ∧ PtrInHeap data.next body ∧
    out.regs .dx = encodePtr environment ∧ PtrInHeap data.next environment ∧
    out.regs .sp = before.regs .sp ∧ out.regs .bx = before.regs .bx ∧
    out.segments = before.segments ∧ out.flags.direction = before.flags.direction ∧
    out.flags.interrupt = before.flags.interrupt ∧ out.flags.trap = before.flags.trap ∧
    SymbolTableRep out names symbolEnd ∧
    (∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat → offset.toNat+1 < 32768 →
      loadWord out .ss offset = loadWord before .ss offset) := by
  obtain ⟨start,sourcePrefix,middle,bindings,bodyPost,symbols⟩ := post
  refine ⟨bodyPost.representation,bodyPost.code,bodyPost.entry,bodyPost.expression,
    bodyPost.expressionBound,bodyPost.environment.trans bindings.resultWord,bindings.resultBound,
    ?_,bodyPost.bx.trans (bindings.bx.trans sourcePrefix.bx),
    bodyPost.segments.trans (bindings.segments.trans sourcePrefix.segments),?_,?_,?_,symbols,?_⟩
  · rw [bodyPost.stack,bindings.stack,sourcePrefix.stack]
    exact apply_body_sub_add _ _
  · exact (congrArg (fun flags => flags.direction) bodyPost.flags).trans
      (bindings.direction.trans sourcePrefix.direction)
  · exact (congrArg (fun flags => flags.interrupt) bodyPost.flags).trans
      (bindings.interrupt.trans sourcePrefix.interrupt)
  · exact (congrArg (fun flags => flags.trap) bodyPost.flags).trans
      (bindings.trap.trans sourcePrefix.trap)
  · intro offset above bounded
    have startAbove : (start.regs .sp).toNat ≤ offset.toNat := Nat.le_trans sourcePrefix.stackOrder above
    have finalWord : loadWord out .ss offset = loadWord middle .ss offset := by
      unfold loadWord
      rw [bodyPost.segments,bodyPost.memory]
    exact finalWord.trans ((bindings.callerWords offset startAbove bounded).trans
      (sourcePrefix.callerWords offset above bounded))

/-- The original anonymous-Apply semantic premises determine a complete
actual path from Apply334 through Pairlis and EvCadr to body Eval409. All runs
of the semantic-derived instruction budget satisfy the same full entry post;
no intermediate machine state or recursive Eval result is a premise. -/
theorem apply_anonymous_body_entry {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (rep : EvalMemoryRep semantic st)
    (functionCell : AssemblyLisp.fetch semantic (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic functionTail = some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis semantic.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (pairlisFinalState semantic data) functionTail = some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (pairlisFinalState semantic data) bodyTail = some (body,rest))
    (functionWord : st.regs .ax = encodePtr (.cell address))
    (argumentWord : st.regs .si = encodePtr arguments) (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (capacity : data.next < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 518 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-6) {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep st names symbolEnd) (separate : symbolEnd ≤ (st.regs .sp).toNat-6) :
    ∃ (rounds : Nat) (out : State),
      ArchitectureCore.Steps (6+(AssemblyLisp.pairlisInstructionCount rounds+3)) st out ∧
      ApplyBodyEntryPost semantic st out data functionTail parameters extended bodyTail body names symbolEnd ∧
      (∀ actual, ArchitectureCore.Steps (6+(AssemblyLisp.pairlisInstructionCount rounds+3)) st actual →
        ApplyBodyEntryPost semantic st actual data functionTail parameters extended bodyTail body names symbolEnd) := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : semantic.data.next+2*rounds < 8192 := by
    rw [← AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  have continueRun : ∀ start : State,
      ApplyAnonymousPost semantic st start functionTail parameters names symbolEnd →
      ∃ out : State,
        ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) start out ∧
        PairlisBodyEntryPost semantic start out data extended bodyTail body names symbolEnd ∧
        (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) start actual →
          PairlisBodyEntryPost semantic start actual data extended bodyTail body names symbolEnd) := by
    intro start sourcePrefix
    have stackNat : (start.regs .sp).toNat = (st.regs .sp).toNat-2 := by
      rw [sourcePrefix.stack]
      exact word_decrement_toNat (st.regs .sp) 2 (by omega)
    have nextLower : 516 ≤ (start.regs .sp).toNat := by rw [stackNat]; omega
    have nextUpper : (start.regs .sp).toNat+1 < 32768 := by rw [stackNat]; omega
    have nextAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
        symbol+3 < (start.regs .sp).toNat-4 := by
      intro symbol car cdr found
      have below := atomicBelow symbol car cdr found
      rw [stackNat]
      omega
    have nextSeparate : symbolEnd ≤ (start.regs .sp).toNat-4 := by rw [stackNat]; omega
    exact pairlis_count_body_entry counted semantic rfl sourcePrefix.representation sourcePrefix.parameters
      (sourcePrefix.arguments.trans argumentWord) (sourcePrefix.environment.trans environmentWord)
      environmentBound (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry space
      (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
      ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic sourcePrefix.symbols
      nextSeparate sourcePrefix.savedTail currentTail currentBody
  have sourcePrefix := apply_anonymous_execution rep functionCell tailCell functionWord loaded entry bx cs ss
    lower upper atomicBelow table separate false
  obtain ⟨out,suffix,post,allSuffix⟩ := continueRun (applyAnonymousPrefix false st) sourcePrefix.2.1
  refine ⟨rounds,out,apply_body_append sourcePrefix.1 suffix,
    ⟨applyAnonymousPrefix false st,sourcePrefix.2.1,post⟩,?_⟩
  intro actual observed
  obtain ⟨actualStart,observedPrefix,observedSuffix⟩ := pairlis_architecture_split
    (n := 6) (m := AssemblyLisp.pairlisInstructionCount rounds+3) observed
  obtain ⟨auxiliary,equal,actualPrefix⟩ := apply_anonymous_actual rep functionCell tailCell functionWord
    loaded entry bx cs ss lower upper atomicBelow table separate observedPrefix
  obtain ⟨_,_,_,allActualSuffix⟩ := continueRun actualStart actualPrefix
  exact ⟨actualStart,actualPrefix,allActualSuffix actual observedSuffix⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_body_entry_contract
#print axioms SectorLisp.X86.apply_anonymous_body_entry
