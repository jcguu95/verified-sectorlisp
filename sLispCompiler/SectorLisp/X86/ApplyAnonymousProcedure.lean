import SectorLisp.X86.ApplyProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem anonymous_procedure_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

/-- Composition lemma for the anonymous Apply case of the simultaneous
machine refinement induction. The body machine induction hypothesis is an
explicit premise, with a common body budget for every allowed prefix state.
The prefix, Pairlis allocation, body expression and original caller return
come from the actual machine proofs. This does not discharge the recursive
Eval obligation or establish arbitrary Apply/evaluator correctness. -/
theorem apply_anonymous_procedure_of_body {effects : AssemblyLisp.PrimitiveEffects}
    {semantic output : AssemblyLisp.EvalState} {st : State} {result : Ptr}
    {events : List BiosEvent} {bodySteps : Nat}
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
    (table : SymbolTableRep st names symbolEnd) (separate : symbolEnd ≤ (st.regs .sp).toNat-6)
    (bodyEval : AssemblyLisp.Eval effects (pairlisFinalState semantic data)
      body extended output result events)
    (bodyMachine : ∀ entryState : State,
      ApplyBodyEntryPost semantic st entryState data functionTail parameters extended bodyTail body names symbolEnd →
      ∃ out : State, ArchitectureCore.Steps bodySteps entryState out ∧
        EvalProcedurePost (pairlisFinalState semantic data) output entryState out result ∧
        (∀ actual, ArchitectureCore.Steps bodySteps entryState actual →
          EvalProcedurePost (pairlisFinalState semantic data) output entryState actual result)) :
    ∃ (rounds : Nat) (out : State),
      ArchitectureCore.Steps ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) st out ∧
      ApplyProcedurePost semantic output st out result ∧
      AssemblyLisp.Apply effects semantic (.cell address) arguments environment output result events ∧
      (∀ actual, ArchitectureCore.Steps
        ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) st actual →
        ApplyProcedurePost semantic output st actual result) := by
  obtain ⟨rounds,entryState,sourceTrace,entryPost,allPrefix⟩ :=
    apply_anonymous_body_entry rep functionCell tailCell bindings currentTail currentBody
      functionWord argumentWord environmentWord environmentBound forward loaded entry capacity bx cs ss
      lower upper atomicBelow table separate
  obtain ⟨out,bodyTrace,bodyPost,allBody⟩ := bodyMachine entryState entryPost
  have frame := apply_body_entry_tail_frame entryPost bindings
  have logical : AssemblyLisp.Apply effects semantic (.cell address) arguments environment output result events :=
    .anonymous functionCell tailCell bindings currentTail currentBody bodyEval
  refine ⟨rounds,out,anonymous_procedure_append sourceTrace bodyTrace,
    apply_tail_post_compose frame bodyPost upper,logical,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedPrefix,observedBody⟩ := pairlis_architecture_split
    (n := 6+(AssemblyLisp.pairlisInstructionCount rounds+3)) (m := bodySteps) observed
  have actualEntryPost := allPrefix actualEntry observedPrefix
  obtain ⟨_,_,_,allActualBody⟩ := bodyMachine actualEntry actualEntryPost
  exact apply_tail_post_compose (apply_body_entry_tail_frame actualEntryPost bindings)
    (allActualBody actual observedBody) upper

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_anonymous_procedure_of_body
