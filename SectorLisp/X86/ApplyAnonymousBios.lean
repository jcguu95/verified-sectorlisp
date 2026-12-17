import SectorLisp.X86.ApplyAnonymousProcedure
import SectorLisp.X86.ApplyNamedBios
import SectorLisp.X86.PairlisBios

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual Pairlis and EvCadr BIOS trace; existing all-architecture entry
proof supplies the current body identity and preserved byte symbol table. -/
theorem pairlis_count_body_bios {data finalData : Lisp.State}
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
      BiosExecution (AssemblyLisp.pairlisInstructionCount rounds+3) machine out
        semantic.world semantic.world [] ∧
      PairlisBodyEntryPost semantic machine out finalData result bodyTail body names symbolEnd := by
  obtain ⟨middle,bindingBios,bindingPost⟩ := pairlis_count_bios_refines run semantic same rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow
  have bodyBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (evcadr_steps bindingPost.code bindingPost.continuation).1))
    semantic.world
  have combined := bios_execution_append bindingBios bodyBios
  have bios : BiosExecution (AssemblyLisp.pairlisInstructionCount rounds+3) machine (evCadr3 middle)
      semantic.world semantic.world [] := by simpa only [List.nil_append] using combined
  obtain ⟨out,steps,post,allActual⟩ := pairlis_count_body_entry run semantic same rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow table separate savedWord tailCell bodyCell
  exact ⟨evCadr3 middle,bios,allActual _ (bios_execution_steps bios)⟩

/-- Actual TEST/JNS and lambda setup preserve the external world. -/
theorem apply_anonymous_prefix_bios {semantic : AssemblyLisp.EvalState} {st : State}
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
    BiosExecution 6 st (applyAnonymousPrefix auxiliary st) semantic.world semantic.world [] ∧
      ApplyAnonymousPost semantic st (applyAnonymousPrefix auxiliary st) functionTail parameters names symbolEnd := by
  have frame := apply_dispatch_frame auxiliary st
  have sourceRep := pairlis_control_eval_memory rep frame
  have sourceCode : RuntimeCodeLoaded (applyDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceEntry := apply_cell_dispatch rep.heap functionCell functionWord entry auxiliary
  have sourceLower : 518 ≤ ((applyDispatch auxiliary st).regs .sp).toNat := by rw [frame.registers]; exact lower
  have sourceUpper : ((applyDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [frame.registers]; exact upper
  have suffix := apply_lambda_execution sourceRep.heap sourceCode sourceEntry
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss) sourceLower sourceUpper
  have bios := bios_execution_append
    (bios_execution_base_steps (apply_dispatch_runtime loaded entry auxiliary) semantic.world)
    (bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift suffix.1)) semantic.world)
  exact ⟨by simpa only [List.nil_append,applyAnonymousPrefix] using bios,
    (apply_anonymous_execution rep functionCell tailCell functionWord loaded entry bx cs ss
      lower upper atomicBelow table separate auxiliary).2.1⟩

/-- Complete anonymous setup, binding and body read from real entry334. -/
theorem apply_anonymous_body_bios {semantic : AssemblyLisp.EvalState} {st : State}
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
      BiosExecution (6+(AssemblyLisp.pairlisInstructionCount rounds+3)) st out
        semantic.world (pairlisFinalState semantic data).world [] ∧
      ApplyBodyEntryPost semantic st out data functionTail parameters extended bodyTail body names symbolEnd := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : semantic.data.next+2*rounds < 8192 := by
    rw [← AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  have continueRun : ∀ start : State,
      ApplyAnonymousPost semantic st start functionTail parameters names symbolEnd →
      ∃ out : State,
        BiosExecution (AssemblyLisp.pairlisInstructionCount rounds+3) start out semantic.world semantic.world [] ∧
        PairlisBodyEntryPost semantic start out data extended bodyTail body names symbolEnd := by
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
    exact pairlis_count_body_bios counted semantic rfl sourcePrefix.representation sourcePrefix.parameters
      (sourcePrefix.arguments.trans argumentWord) (sourcePrefix.environment.trans environmentWord)
      environmentBound (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry space
      (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
      ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic sourcePrefix.symbols
      nextSeparate sourcePrefix.savedTail currentTail currentBody
  have sourcePrefix := apply_anonymous_prefix_bios rep functionCell tailCell functionWord loaded entry bx cs ss
    lower upper atomicBelow table separate false
  obtain ⟨out,suffixBios,post⟩ := continueRun (applyAnonymousPrefix false st) sourcePrefix.2
  have combined := bios_execution_append sourcePrefix.1 suffixBios
  refine ⟨rounds,out,?_,⟨applyAnonymousPrefix false st,sourcePrefix.2,post⟩⟩
  simpa only [List.nil_append,pairlisFinalState] using combined

/-- Real anonymous Apply followed by a genuine body Eval BIOS child. Counts
include child firmware; extended DX, events, world and original caller survive.
This is a mutual-induction case with its body IH still explicit. -/
theorem apply_car_first_anonymous_bios_of_body {effects : AssemblyLisp.PrimitiveEffects}
    {semantic output : AssemblyLisp.EvalState} {st : State} {result : Ptr}
    {events : List BiosEvent}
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
    (bodyEval : AssemblyLisp.CarFirst.Eval effects (pairlisFinalState semantic data)
      body extended output result events)
    (bodyMachine : ∀ entryState : State,
      ApplyBodyEntryPost semantic st entryState data functionTail parameters extended bodyTail body names symbolEnd →
      ∃ (bodySteps : Nat) (out : State),
        BiosExecution bodySteps entryState out (pairlisFinalState semantic data).world output.world events ∧
        EvalProcedurePost (pairlisFinalState semantic data) output entryState out result) :
    ∃ (rounds bodySteps : Nat) (out : State),
      BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) st out
        semantic.world output.world events ∧
      ArchitectureCore.Steps ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) st out ∧
      ApplyProcedurePost semantic output st out result ∧
      AssemblyLisp.CarFirst.Apply effects semantic (.cell address) arguments environment output result events := by
  obtain ⟨rounds,entryState,prefixBios,entryPost⟩ := apply_anonymous_body_bios rep functionCell tailCell bindings
    currentTail currentBody functionWord argumentWord environmentWord environmentBound forward loaded entry capacity
    bx cs ss lower upper atomicBelow table separate
  obtain ⟨bodySteps,out,bodyBios,bodyPost⟩ := bodyMachine entryState entryPost
  have wholeBios : BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) st out
      semantic.world output.world events := by
    simpa only [List.nil_append] using bios_execution_append prefixBios bodyBios
  exact ⟨rounds,bodySteps,out,wholeBios,bios_execution_steps wholeBios,
    apply_tail_post_compose (apply_body_entry_tail_frame entryPost bindings) bodyPost upper,
    AssemblyLisp.CarFirst.Apply.anonymous functionCell tailCell bindings currentTail currentBody bodyEval⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_body_bios
#print axioms SectorLisp.X86.apply_anonymous_prefix_bios
#print axioms SectorLisp.X86.apply_anonymous_body_bios
#print axioms SectorLisp.X86.apply_car_first_anonymous_bios_of_body
