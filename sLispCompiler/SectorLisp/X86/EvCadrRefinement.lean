import SectorLisp.X86.EvCadrMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem evcadr_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

/-- The intermediate state is part of the result: the actual binding run ends
at 404, its real saved word supplies the body continuation, and the resulting
machine enters Eval at 409 with the bound environment and unchanged names. -/
def PairlisBodyEntryPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (data : Lisp.State) (environment bodyTail body : Ptr) (names : SymbolNames) (symbolEnd : Nat) : Prop :=
  ∃ middle : State, PairlisRunPost semantic before middle data environment ∧
    EvCadrPost (pairlisFinalState semantic data) middle out bodyTail body ∧
    SymbolTableRep out names symbolEnd

/-- Complete counted Pairlis plus the actual three-instruction EvCadr suffix.
The input contains current semantic fetch premises, as in anonymous Apply;
no machine intermediate state or suffix result is assumed. -/
theorem pairlis_count_body_entry {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data = data) {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (space : data.next+2*rounds < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep machine names symbolEnd)
    (separate : symbolEnd ≤ (machine.regs .sp).toNat-4) {saved ignored bodyTail body rest : Ptr}
    (savedWord : loadWord machine .ss (machine.regs .sp) = encodePtr saved)
    (tailCell : AssemblyLisp.fetch (pairlisFinalState semantic finalData) saved = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (pairlisFinalState semantic finalData) bodyTail = some (body,rest)) :
    ∃ out : State,
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) machine out ∧
      PairlisBodyEntryPost semantic machine out finalData result bodyTail body names symbolEnd ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) machine actual →
        PairlisBodyEntryPost semantic machine actual finalData result bodyTail body names symbolEnd) := by
  obtain ⟨middle,trace,post,namesPost,allActual⟩ := pairlis_count_names_refines run semantic same rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow table separate
  have continuation := pairlis_post_evcadr post bx upper savedWord tailCell bodyCell
  have finalNames : SymbolTableRep (evCadr3 middle) names symbolEnd := by
    intro offset name found
    have represented := namesPost offset name found
    refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
    intro i inside
    rw [continuation.2.1.segments,continuation.2.1.memory]
  refine ⟨evCadr3 middle,evcadr_append trace continuation.1,
    ⟨middle,post,continuation.2.1,finalNames⟩,?_⟩
  intro actual observed
  obtain ⟨actualMiddle,first,suffix⟩ := pairlis_architecture_split
    (n := AssemblyLisp.pairlisInstructionCount rounds) (m := 3) observed
  have actualPost := (allActual actualMiddle first).1
  have actualNames := (allActual actualMiddle first).2
  have actualContinuation := pairlis_post_evcadr actualPost bx upper savedWord tailCell bodyCell
  have bodyPost := actualContinuation.2.2 actual suffix
  refine ⟨actualMiddle,actualPost,bodyPost,?_⟩
  intro offset name found
  have represented := actualNames offset name found
  refine ⟨represented.1,symbolName_frame represented.2 ?_⟩
  intro i inside
  rw [bodyPost.segments,bodyPost.memory]

/-- Original finite Pairlis semantics supplies the count and final capacity
supplies all allocation bounds. Every admitted full trace reaches the same
typed Eval-entry contract, including the real saved caller word and names. -/
theorem pairlis_semantics_body_entry {semantic : AssemblyLisp.EvalState} {machine : State}
    {parameters arguments environment result : Ptr} {finalData : Lisp.State}
    (run : AssemblyLisp.Pairlis semantic.data parameters arguments environment finalData result)
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (capacity : finalData.next < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) {names : SymbolNames} {symbolEnd : Nat}
    (table : SymbolTableRep machine names symbolEnd)
    (separate : symbolEnd ≤ (machine.regs .sp).toNat-4) {saved ignored bodyTail body rest : Ptr}
    (savedWord : loadWord machine .ss (machine.regs .sp) = encodePtr saved)
    (tailCell : AssemblyLisp.fetch (pairlisFinalState semantic finalData) saved = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (pairlisFinalState semantic finalData) bodyTail = some (body,rest)) :
    ∃ (rounds : Nat) (out : State),
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) machine out ∧
      PairlisBodyEntryPost semantic machine out finalData result bodyTail body names symbolEnd ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds+3) machine actual →
        PairlisBodyEntryPost semantic machine actual finalData result bodyTail body names symbolEnd) := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  have space : semantic.data.next+2*rounds < 8192 := by
    rw [← AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  obtain ⟨out,trace,post,allActual⟩ := pairlis_count_body_entry counted semantic rfl rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow table separate savedWord tailCell bodyCell
  exact ⟨rounds,out,trace,post,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_body_entry
#print axioms SectorLisp.X86.pairlis_semantics_body_entry
