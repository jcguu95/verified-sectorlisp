import SectorLisp.X86.PairlisBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Complete actual Pairlis runs preserve every physical byte outside the
shared four-byte stack interval and the entire semantic allocation interval.
The induction splits observed traces; it does not assume a child byte frame. -/
theorem pairlis_count_byte_frame {data finalData : Lisp.State}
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
      symbol+3 < (machine.regs .sp).toNat-4) {out : State}
    (actual : ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out)
    {address : Address} (outside : PairlisByteOutside machine data.next finalData.next address) :
    out.memory address = machine.memory address := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow out actual address outside
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow out actual address outside
    obtain ⟨auxiliary,equal⟩ := pairlis_dispatch_actual loaded entry actual
    subst out
    exact congrFun (pairlis_dispatch_frame auxiliary machine).memory address
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow out actual address outside
    have inputParameters : Lisp.fetch semantic.data.heap parameters = some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments = some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2 < 8192 := by rw [same]; omega
    have normalized : ArchitectureCore.Steps (25+AssemblyLisp.pairlisInstructionCount rounds) machine out := by
      simpa only [AssemblyLisp.pairlis_instruction_count_succ] using actual
    obtain ⟨middle,observedIteration,observedSuffix⟩ := pairlis_architecture_split
      (n := 25) (m := AssemblyLisp.pairlisInstructionCount rounds) normalized
    obtain ⟨auxiliary,equal,sourcePrefix⟩ := pairlis_iteration_actual_refines rep inputParameters inputArguments
      parameterWord argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper
      atomicBelow observedIteration
    have frontier := AssemblyLisp.pairlis_count_frontier tail
    change finalData.next = data.next+2+2*rounds at frontier
    have currentOutside : PairlisByteOutside machine semantic.data.next (semantic.data.next+2) address := by
      constructor
      · exact outside.1
      · rw [same]
        rcases outside.2 with below | above
        · exact Or.inl below
        · exact Or.inr (by omega)
    have firstFrame : middle.memory address = machine.memory address := by
      rw [equal]
      exact pairlis_iteration_byte_frame rep inputParameters inputArguments parameterWord argumentWord
        forward loaded entry currentRoom bx cs ss lower upper atomicBelow auxiliary currentOutside
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data =
        Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1 < data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds < 8192 := by
      change data.next+2+2*rounds < 8192
      omega
    have nextEnvironmentWord : middle.regs .dx = encodePtr (.cell (data.next+1)) := by
      simpa only [same] using sourcePrefix.newEnvironment
    have nextLower : 516 ≤ (middle.regs .sp).toNat := by rw [sourcePrefix.stack]; exact lower
    have nextUpper : (middle.regs .sp).toNat+1 < 32768 := by rw [sourcePrefix.stack]; exact upper
    have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol = some (car,cdr) →
        symbol+3 < (middle.regs .sp).toNat-4 := by
      intro symbol car cdr defined
      rw [sourcePrefix.stack]
      exact atomicBelow symbol car cdr defined
    have nextOutside : PairlisByteOutside middle
        (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next finalData.next address := by
      constructor
      · simpa only [sourcePrefix.stack] using outside.1
      · change address.toNat < 64512+4*(data.next+2) ∨ 64512+4*finalData.next ≤ address.toNat
        rcases outside.2 with below | above
        · exact Or.inl (by omega)
        · exact Or.inr above
    have suffixFrame := ih (semantic := nextSemantic) (same := nextSame) (machine := middle)
      sourcePrefix.representation sourcePrefix.parameters sourcePrefix.arguments nextEnvironmentWord nextBound
      (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry nextSpace
      (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
      ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic observedSuffix nextOutside
    exact suffixFrame.trans firstFrame

/-- Every admitted full run retains the exact names and terminating NUL bytes,
alongside the machine/semantic post. Only the input table separation and actual
instruction-derived byte frame are used; token spellings and lengths are not
restricted beyond the represented table bounds. -/
theorem pairlis_count_names_refines {data finalData : Lisp.State}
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
    (separate : symbolEnd ≤ (machine.regs .sp).toNat-4) :
    ∃ out : State,
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result ∧
      SymbolTableRep out names symbolEnd ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
        PairlisRunPost semantic machine actual finalData result ∧ SymbolTableRep actual names symbolEnd) := by
  obtain ⟨out,trace,post,allPost⟩ := pairlis_count_machine_refines run semantic same rep parameterWord
    argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  have preserve : ∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
      SymbolTableRep actual names symbolEnd := by
    intro actual observed
    apply pairlis_bytes_symbol_table (oldNext := data.next) (newNext := finalData.next)
      table rep.heap.ds (allPost actual observed).segments separate
    intro address outside
    exact pairlis_count_byte_frame run semantic same rep parameterWord argumentWord environmentWord
      environmentBound forward loaded entry space bx cs ss lower upper atomicBelow observed outside
  exact ⟨out,trace,post,preserve out trace,fun actual observed => ⟨allPost actual observed,preserve actual observed⟩⟩

/-- The original finite semantic derivation determines the instruction budget
and preserves the full byte-encoded symbol table in every actual execution.
Final semantic capacity supplies space; no machine post is an input. -/
theorem pairlis_semantics_names_refines {semantic : AssemblyLisp.EvalState} {machine : State}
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
    (separate : symbolEnd ≤ (machine.regs .sp).toNat-4) :
    ∃ (rounds : Nat) (out : State),
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result ∧
      SymbolTableRep out names symbolEnd ∧
      (∀ actual, ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine actual →
        PairlisRunPost semantic machine actual finalData result ∧ SymbolTableRep actual names symbolEnd) := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics run
  have space : semantic.data.next+2*rounds < 8192 := by
    rw [← AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  obtain ⟨out,trace,post,namesPost,allActual⟩ := pairlis_count_names_refines counted semantic rfl rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow table separate
  exact ⟨rounds,out,trace,post,namesPost,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_byte_frame
#print axioms SectorLisp.X86.pairlis_count_names_refines

#print axioms SectorLisp.X86.pairlis_semantics_names_refines
