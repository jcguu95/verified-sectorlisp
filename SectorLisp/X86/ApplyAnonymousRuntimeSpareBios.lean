import SectorLisp.AssemblyConcreteEval
import SectorLisp.X86.ApplyAnonymousLowerFrame
import SectorLisp.X86.PairlisRuntimeSpareBios
import SectorLisp.X86.ApplyAnonymousBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual finite Pairlis followed by POP/CDR/CAR reaches body Eval409 with
the semantic updated data and the entire original name/spare interval. The
body pointer is fetched from the post-Pairlis heap, not the saved old tail. -/
theorem pairlis_count_body_runtime_spare_bios {data finalData : Lisp.State}
    {parameters arguments environment result saved ignored bodyTail body rest : Ptr}
    {rounds limit : Nat} (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : RuntimeEvalState) (same : semantic.eval.data=data) {machine : State}
    (rep : RuntimeSpareRep semantic machine limit)
    (parameterWord : machine.regs .di=encodePtr parameters) (argumentWord : machine.regs .si=encodePtr arguments)
    (environmentWord : machine.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.eval.data.next environment)
    (forward : machine.flags.direction=false) (loaded : RuntimeCodeLoaded machine) (entry : machine.ip=344)
    (space : data.next+2*rounds<8192) (bx : machine.regs .bx=2)
    (cs : machine.segments .cs=0x7c0) (ss : machine.segments .ss=0x7c0)
    (lower : 516≤(machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(machine.regs .sp).toNat-4)
    (floor : limit<(machine.regs .sp).toNat-4)
    (savedWord : loadWord machine .ss (machine.regs .sp)=encodePtr saved)
    (tailCell : AssemblyLisp.fetch (runtimePairlis semantic finalData).eval saved=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (runtimePairlis semantic finalData).eval bodyTail=some (body,rest)) :
    ∃ out, BiosExecution (AssemblyLisp.pairlisInstructionCount rounds+3) machine out
        semantic.eval.world semantic.eval.world [] ∧
      PairlisBodyEntryPost semantic.eval machine out finalData result bodyTail body (runtimeNames semantic) semantic.finish ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit := by
  have table : SymbolTableRep machine (runtimeNames semantic) semantic.finish := symbol_scan_to_table rep.runtime.symbols
  have ordered := rep.spare.ordered
  have separate : semantic.finish≤(machine.regs .sp).toNat-4 := by omega
  obtain ⟨middle,bindingBios,bindingPost,bindingRep,allSpare⟩ := pairlis_count_runtime_spare_bios run semantic same rep
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow floor
  have suffix := evcadr_steps bindingPost.code bindingPost.continuation
  have suffixBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift suffix.1)) semantic.eval.world
  have bios : BiosExecution (AssemblyLisp.pairlisInstructionCount rounds+3) machine (evCadr3 middle)
      semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append] using bios_execution_append bindingBios suffixBios
  obtain ⟨other,trace,otherPost,allActual⟩ := pairlis_count_body_entry run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper
    atomicBelow table separate savedWord tailCell bodyCell
  have bodyPost := allActual (evCadr3 middle) (bios_execution_steps bios)
  have returned := evcadr_result middle
  have represented := runtime_spare_readonly_rep bindingRep (evcadr_eval_memory bindingRep.runtime.evaluation)
    returned.2.2.2.2.2.2.2.2.1 returned.2.2.2.2.2.2.2.2.2.1
  exact ⟨evCadr3 middle,bios,bodyPost,represented⟩

/-- Actual Apply334 anonymous setup, full finite Pairlis and body reads reach
Eval409. The six-byte common floor protects the prefix saved word and both
Pairlis calls. Names and the spare suffix are derived for that actual entry. -/
theorem apply_anonymous_body_runtime_spare_bios {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    {address : Nat} {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} (rep : RuntimeSpareRep semantic before limit)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis semantic.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis semantic data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis semantic data).eval bodyTail=some (body,rest))
    (functionWord : before.regs .ax=encodePtr (.cell address))
    (argumentWord : before.regs .si=encodePtr arguments) (environmentWord : before.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.eval.data.next environment)
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before) (entry : before.ip=334)
    (capacity : data.next<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-6)
    (floor : limit<(before.regs .sp).toNat-6) :
    ∃ rounds out, BiosExecution (6+(AssemblyLisp.pairlisInstructionCount rounds+3)) before out
        semantic.eval.world (runtimePairlis semantic data).eval.world [] ∧
      ApplyBodyEntryPost semantic.eval before out data functionTail parameters extended bodyTail body
        (runtimeNames semantic) semantic.finish ∧ RuntimeSpareRep (runtimePairlis semantic data) out limit := by
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : semantic.eval.data.next+2*rounds<8192 := by
    rw [←AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  have table : SymbolTableRep before (runtimeNames semantic) semantic.finish := symbol_scan_to_table rep.runtime.symbols
  have ordered := rep.spare.ordered
  have separate : semantic.finish≤(before.regs .sp).toNat-6 := by omega
  have actualPrefix := apply_anonymous_prefix_bios rep.runtime.evaluation functionCell tailCell functionWord loaded entry bx cs ss
    lower upper atomicBelow table separate false
  have prefixFrame := apply_anonymous_runtime_lower_frame rep.runtime.evaluation.heap.ds ss lower upper rep.spare.bounded (by omega) false
  have prefixRep := runtime_lower_frame_rep (output := semantic) rep actualPrefix.2.representation rfl rfl prefixFrame
  have stack : ((applyAnonymousPrefix false before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [actualPrefix.2.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have nextAtomic : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<((applyAnonymousPrefix false before).regs .sp).toNat-4 := by
    intro symbol car cdr defined
    have bound := atomicBelow symbol car cdr defined
    rw [stack]
    omega
  obtain ⟨out,suffixBios,post,represented⟩ := pairlis_count_body_runtime_spare_bios counted semantic rfl prefixRep
    actualPrefix.2.parameters (actualPrefix.2.arguments.trans argumentWord)
    (actualPrefix.2.environment.trans environmentWord)
    environmentBound (actualPrefix.2.direction.trans forward) actualPrefix.2.code actualPrefix.2.entry space
    (actualPrefix.2.bx.trans bx) ((congrFun actualPrefix.2.segments .cs).trans cs)
    ((congrFun actualPrefix.2.segments .ss).trans ss)
    (by rw [stack]; omega) (by rw [stack]; omega) nextAtomic (by rw [stack]; omega)
    actualPrefix.2.savedTail currentTail currentBody
  have bios := bios_execution_append actualPrefix.1 suffixBios
  exact ⟨rounds,out,by simpa only [List.nil_append,runtimePairlis] using bios,
    ⟨applyAnonymousPrefix false before,actualPrefix.2,post⟩,represented⟩

/-- The anonymous case of the full concrete mutual refinement. Its actual
prefix derives all body-entry/spare information. Only the recursive body Eval
IH remains a premise, with exact concrete metadata and ordered BIOS events. -/
theorem apply_runtime_anonymous_bios_of_body {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {semantic output : RuntimeEvalState}
    {before : State} {limit : Nat} {result : Ptr} {events : List BiosEvent}
    {address : Nat} {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} (rep : RuntimeSpareRep semantic before limit)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis semantic.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis semantic data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis semantic data).eval bodyTail=some (body,rest))
    (functionWord : before.regs .ax=encodePtr (.cell address))
    (argumentWord : before.regs .si=encodePtr arguments) (environmentWord : before.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.eval.data.next environment)
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before) (entry : before.ip=334)
    (capacity : data.next<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-6)
    (floor : limit<(before.regs .sp).toNat-6)
    (bodyEval : AssemblyConcrete.Eval readerContext printContext (runtimePairlis semantic data) body extended output result events)
    (bodyMachine : ∀ entryState : State,
      ApplyBodyEntryPost semantic.eval before entryState data functionTail parameters extended bodyTail body
        (runtimeNames semantic) semantic.finish → RuntimeSpareRep (runtimePairlis semantic data) entryState limit →
      ∃ bodySteps out, BiosExecution bodySteps entryState out (runtimePairlis semantic data).eval.world output.eval.world events ∧
        EvalProcedurePost (runtimePairlis semantic data).eval output.eval entryState out result ∧ RuntimeSpareRep output out limit) :
    ∃ rounds bodySteps out,
      BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) before out
        semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Apply readerContext printContext semantic (.cell address) arguments environment output result events := by
  obtain ⟨rounds,entryState,prefixBios,entryPost,entryRep⟩ := apply_anonymous_body_runtime_spare_bios rep
    functionCell tailCell bindings currentTail currentBody functionWord argumentWord environmentWord environmentBound
    forward loaded entry capacity bx cs ss lower upper atomicBelow floor
  obtain ⟨bodySteps,out,bodyBios,bodyPost,outputRep⟩ := bodyMachine entryState entryPost entryRep
  have whole : BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) before out
      semantic.eval.world output.eval.world events := by
    simpa only [List.nil_append] using bios_execution_append prefixBios bodyBios
  exact ⟨rounds,bodySteps,out,whole,
    apply_tail_post_compose (apply_body_entry_tail_frame entryPost bindings) bodyPost upper,outputRep,
    AssemblyConcrete.Apply.anonymous functionCell tailCell bindings currentTail currentBody bodyEval⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_body_runtime_spare_bios
#print axioms SectorLisp.X86.apply_anonymous_body_runtime_spare_bios
#print axioms SectorLisp.X86.apply_runtime_anonymous_bios_of_body
