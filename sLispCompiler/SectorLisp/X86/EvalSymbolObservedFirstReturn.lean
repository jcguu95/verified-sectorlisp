import SectorLisp.X86.EvalSymbolObservedEntry
import SectorLisp.X86.AssocCountObservedLoop

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem symbol_observed_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments)
    (frontier : after.regs .cx = before.regs .cx) : MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans represented.ds,represented.capacity,
    frontier.trans represented.frontier,represented.domain,represented.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using represented.encoded address car cdr cell


/-- Actual nonzero symbol first return is three dispatch instructions, one
Assoc entry MOV, four instructions per miss and the seven-step hit loop.
All original resource conditions are carried through actual readonly frames.
Semantic lookup determines the miss index, never a matching machine budget. -/
theorem eval_symbol_count_observed_first_return {semantic : AssemblyLisp.EvalState}
    {symbol misses count : Nat} {environment result : Ptr} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (different : symbol≠0)
    (lookup : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment result misses)
    (rep : EvalMemoryRep semantic before) (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (bound : PtrInHeap semantic.data.next (.atom symbol)) (word : before.regs .ax=encodePtr (.atom symbol))
    (environmentWord : before.regs .dx=encodePtr environment) (bx : before.regs .bx=2)
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=4*misses+11 ∧ AssocPost before actual semantic.data.heap semantic.data.next result ∧
      EvalMemoryRep semantic actual ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have words := eval_symbol_input_word (semantic := semantic) different bound word
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨auxiliary,dispatchCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,dispatchIp⟩ :=
    eval_symbol_bounded_until_dispatch code entry words.1 words.2 (Nat.le_refl _) excluded observed
  have dispatchRep := eval_readonly_memory rep dispatchFrame
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨loopCount,enterCost,loopTail,enterCode,enterFrame,enterIp,environmentRead⟩ :=
    assoc_bounded_until_enter dispatchCode dispatchIp
      (by simpa only [dispatchSp] using Nat.le_refl (before.regs .sp).toNat) excluded dispatchTail
  have enterSp : (assocEnter (evalAtomSymbol auxiliary before)).regs .sp=before.regs .sp :=
    (enterFrame.registers .sp (by decide) (by decide)).trans dispatchSp
  have pre : AssocPre (assocEnter (evalAtomSymbol auxiliary before))
      semantic.data.heap semantic.data.next (.atom symbol) environment := by
    refine ⟨symbol_observed_heap_frame dispatchRep.heap enterFrame.memory enterFrame.segments
        (enterFrame.registers .cx (by decide) (by decide)),enterCode,enterIp,bound,
      (enterFrame.registers .ax (by decide) (by decide)).trans ((congrFun dispatchFrame.registers .ax).trans word),
      environmentRead.trans ((congrFun dispatchFrame.registers .dx).trans environmentWord),
      (enterFrame.registers .bx (by decide) (by decide)).trans ((congrFun dispatchFrame.registers .bx).trans bx),?_,
      enterFrame.direction.trans (dispatchFrame.direction.trans forward),
      (congrFun enterFrame.segments .cs).trans ((congrFun dispatchFrame.segments .cs).trans cs),
      (congrFun enterFrame.segments .ss).trans ((congrFun dispatchFrame.segments .ss).trans ss),?_,?_⟩
    · rw [enterFrame.segments,dispatchFrame.segments]
      exact es
    · rw [enterSp]
      exact lower
    · rw [enterSp]
      exact upper
  have actualLoop : BiosExecutionUntil
      (fun current => ((assocEnter (evalAtomSymbol auxiliary before)).regs .sp).toNat<
        (current.regs .sp).toNat) loopCount (assocEnter (evalAtomSymbol auxiliary before))
      actual world after events := by
    simpa only [enterSp] using loopTail
  obtain ⟨loopCost,loopPost,worldSame,eventsEmpty,loopCpu,loopBios⟩ :=
    assoc_count_loop_observed_refines lookup pre actualLoop
  have post := assoc_post_transport (eval_readonly_assoc_frame dispatchFrame)
    (assoc_post_transport enterFrame loopPost)
  exact ⟨by omega,post,eval_memory_assoc rep post,worldSame,eventsEmpty,
    bios_until_steps observed,bios_until_raw observed⟩

/-- Counted semantic symbol lookup discharges the common Eval observed goal
for every uniform initial caller, with full heap/name/cache/spare return and
exact world/events. ES=DS and the stack floor follow from the entry itself. -/
theorem runtime_eval_symbol_count_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol misses : Nat} {environment result : Ptr}
    (different : symbol≠0)
    (lookup : AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment result misses) :
    RuntimeEvalObservedGoal semantic semantic limit reserve (.atom symbol) environment result [] := by
  intro before parent invariant count actual after events observed
  have es : before.segments .es=before.segments .ds :=
    parent.es.trans parent.representation.runtime.evaluation.heap.ds.symm
  have lower : 512≤(before.regs .sp).toNat := by
    have bound := parent.room.lower
    omega
  obtain ⟨countSame,post,evaluation,worldSame,eventsEmpty,cpu,bios⟩ :=
    eval_symbol_count_observed_first_return different lookup parent.representation.runtime.evaluation
      parent.code parent.entry parent.expressionBound parent.expressionWord parent.environmentWord parent.bx
      es parent.direction parent.cs parent.ss lower parent.room.upper observed
  have procedure := eval_readonly_procedure_post parent.code post evaluation
  have rep := runtime_spare_readonly_rep parent.representation evaluation post.memory post.segments
  exact ⟨procedure,rep,eventsEmpty,worldSame,cpu,bios⟩

/-- Ordinary finite Assoc semantics supplies the miss count. No machine
budget or output representation is an input to this universal Eval goal. -/
theorem runtime_eval_symbol_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {environment result : Ptr}
    (different : symbol≠0)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment result) :
    RuntimeEvalObservedGoal semantic semantic limit reserve (.atom symbol) environment result [] := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics lookup
  exact runtime_eval_symbol_count_observed_goal different counted

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_symbol_count_observed_first_return
#print axioms SectorLisp.X86.runtime_eval_symbol_count_observed_goal
#print axioms SectorLisp.X86.runtime_eval_symbol_observed_goal
