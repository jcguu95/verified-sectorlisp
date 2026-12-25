import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.EvalCondBios
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual ten-instruction COND dispatch preserves the complete runtime
representation, including every zero spare byte through the shared limit.
Its Evcon390 representation is derived from decoded instructions and the
semantic cell fetch, rather than assumed as a recursive entry premise. -/
theorem eval_runtime_cond_dispatch_spare_bios {semantic : RuntimeEvalState}
    {before : State} {limit address : Nat} {clauses : Ptr}
    (rep : RuntimeSpareRep semantic before limit)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=409) (auxiliary : Bool) :
    BiosExecution 10 before (evalCondRun auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvalCondEntryPost semantic.eval before (evalCondRun auxiliary before) clauses ∧
      RuntimeSpareRep semantic (evalCondRun auxiliary before) limit := by
  have dispatch := eval_cond_dispatch_bios rep.runtime.evaluation cell expressionWord forward loaded entry auxiliary
  exact ⟨dispatch.1,dispatch.2,
    runtime_spare_readonly_rep rep dispatch.2.representation dispatch.2.frame.memory dispatch.2.frame.segments⟩

/-- The concrete Eval.conditional case executes the actual409 dispatch and
then a genuine recursive Evcon execution. The decoded tail frame transports
the environment and restores the original caller post; worlds, ordered events,
updated symbols and the shared spare suffix survive the whole execution.
The Evcon machine IH is still an explicit mutual-induction obligation. -/
theorem eval_runtime_cond_bios_of_evcon {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (environmentWord : before.regs .dx=encodePtr environment)
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before)
    (entry : before.ip=409) (upper : (before.regs .sp).toNat+1<32768)
    (evconEval : AssemblyConcrete.Evcon readerContext printContext input clauses environment output result events)
    (evconMachine : ∀ evconEntry : State,
      EvalCondEntryPost input.eval before evconEntry clauses →
      RuntimeSpareRep input evconEntry limit → evconEntry.regs .dx=encodePtr environment →
      ∃ evconSteps out, BiosExecution evconSteps evconEntry out input.eval.world output.eval.world events ∧
        EvalProcedurePost input.eval output.eval evconEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ evconSteps out, BiosExecution (10+evconSteps) before out input.eval.world output.eval.world events ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Eval readerContext printContext input (.cell address) environment output result events := by
  have dispatch := eval_runtime_cond_dispatch_spare_bios rep cell expressionWord forward loaded entry false
  have sourceEnvironment : (evalCondRun false before).regs .dx=encodePtr environment :=
    (dispatch.2.1.frame.registers .dx (by decide) (by decide) (by decide)).trans environmentWord
  obtain ⟨evconSteps,out,evconBios,evconPost,outputRep⟩ :=
    evconMachine (evalCondRun false before) dispatch.2.1 dispatch.2.2 sourceEnvironment
  have combined := bios_execution_append dispatch.1 evconBios
  exact ⟨evconSteps,out,by simpa only [List.nil_append] using combined,
    eval_tail_post_compose (eval_cond_entry_tail_frame dispatch.2.1) evconPost upper,
    outputRep,AssemblyConcrete.Eval.conditional cell evconEval⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_cond_dispatch_spare_bios
#print axioms SectorLisp.X86.eval_runtime_cond_bios_of_evcon
