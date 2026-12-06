import SectorLisp.X86.EvalCondDispatch
import SectorLisp.X86.EvalTailFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem cond_procedure_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem cond_procedure_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

/-- The real COND dispatch preserves the original return slot, environment,
heap and cache despite consuming AX/SI/DI. It is a tail transfer to Evcon,
so no extra GC or stack return word is introduced by this frame. -/
theorem eval_cond_entry_tail_frame {semantic : AssemblyLisp.EvalState} {before out : State} {clauses : Ptr}
    (post : EvalCondEntryPost semantic before out clauses) : EvalTailFrame semantic semantic before out := by
  have frame := post.frame
  refine ⟨post.representation,post.code,
    frame.registers .sp (by decide) (by decide) (by decide),
    frame.registers .dx (by decide) (by decide) (by decide),
    frame.registers .bx (by decide) (by decide) (by decide),
    frame.segments,frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

/-- Conditional Eval's actual ten-instruction COND dispatch plus a genuine
recursive Evcon machine theorem gives the complete original caller return.
Every admitted full trace recovers its own TEST AF and Evcon entry contract.
The Evcon machine hypothesis/common budget remains an obligation of the final
mutual induction; this lemma proves neither general I/O nor that hypothesis. -/
theorem eval_cond_procedure_of_evcon (effects : AssemblyLisp.PrimitiveEffects)
    {input output : AssemblyLisp.EvalState} {before : State}
    {address : Nat} {clauses environment result : Ptr} {events : List BiosEvent} {evconSteps : Nat}
    (rep : EvalMemoryRep input before)
    (cell : AssemblyLisp.fetch input (.cell address) = some (.atom 18,clauses))
    (expressionWord : before.regs .ax = encodePtr (.cell address))
    (environmentWord : before.regs .dx = encodePtr environment)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip = 409) (upper : (before.regs .sp).toNat+1 < 32768)
    (logicalEvcon : AssemblyLisp.Evcon effects input clauses environment output result events)
    (evconMachine : ∀ evconEntry : State, EvalCondEntryPost input before evconEntry clauses →
      ∃ out : State, ArchitectureCore.Steps evconSteps evconEntry out ∧
        EvalProcedurePost input output evconEntry out result ∧
        (∀ actual, ArchitectureCore.Steps evconSteps evconEntry actual →
          EvalProcedurePost input output evconEntry actual result)) :
    ∃ out : State, ArchitectureCore.Steps (10+evconSteps) before out ∧
      EvalProcedurePost input output before out result ∧
      AssemblyLisp.Eval effects input (.cell address) environment output result events ∧
      (∀ actual, ArchitectureCore.Steps (10+evconSteps) before actual →
        EvalProcedurePost input output before actual result) := by
  have dispatch := eval_cond_dispatch_execution rep cell expressionWord forward loaded entry false
  obtain ⟨out,evconTrace,evconPost,allEvcon⟩ := evconMachine (evalCondRun false before) dispatch.2.1
  refine ⟨out,cond_procedure_append dispatch.1 evconTrace,
    eval_tail_post_compose (eval_cond_entry_tail_frame dispatch.2.1) evconPost upper,
    AssemblyLisp.Eval.conditional cell logicalEvcon,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedDispatch,observedEvcon⟩ :=
    cond_procedure_split (n := 10) (m := evconSteps) observed
  have actualDispatch := eval_cond_dispatch_actual rep cell expressionWord forward loaded entry observedDispatch
  obtain ⟨_,_,_,allActualEvcon⟩ := evconMachine actualEntry actualDispatch
  exact eval_tail_post_compose (eval_cond_entry_tail_frame actualDispatch)
    (allActualEvcon actual observedEvcon) upper

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_entry_tail_frame
#print axioms SectorLisp.X86.eval_cond_procedure_of_evcon
