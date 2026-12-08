import SectorLisp.X86.EvalRuntimeApplicationDispatch
import SectorLisp.X86.EvalApplicationRuntimeSpareBios
import SectorLisp.X86.EvalApplicationEntry

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The full concrete general-application Eval case starts at real409, derives
its ten-instruction typed429 dispatch and full runtime/spare frame, then executes
both genuine recursive callees and car-first GC. Exact semantic metadata,
ordered BIOS events and the original caller survive the complete composition.
The two recursive machine IHs remain the simultaneous-induction obligations. -/
theorem eval_runtime_application_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle current : RuntimeEvalState}
    {before : State} {limit address : Nat} {function arguments values environment result root : Ptr}
    {firstEvents secondEvents : List BiosEvent} {heap : Heap} {next : Nat} {v : Value}
    (rep : RuntimeSpareRep input before limit)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (environmentWord : before.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap input.eval.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=409)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (upper : (before.regs .sp).toNat+1<32768)
    (valid : HeapInvariant current.eval.data.heap current.eval.data.next) (value : Represents current.eval.data.heap result v)
    (gcStack : 516+4*(v.depth+1)≤(before.regs .sp).toNat) (capacity : current.eval.data.next+v.cells<8192)
    (initialFields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<input.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr)
    (gcSpareFloor : limit+1+4+4*(v.depth+1)≤(before.regs .sp).toNat)
    (evlisEval : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyEval : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result heap next root)
    (evlisMachine : ∀ evlisEntry : State,
      EvalApplicationEvlisPre input.eval (evalCondRun false before) evlisEntry function arguments environment → RuntimeSpareRep input evlisEntry limit →
      ∃ evlisSteps returned, BiosExecution evlisSteps evlisEntry returned input.eval.world middle.eval.world firstEvents ∧
        EvlisProcedurePost input.eval middle.eval evlisEntry returned values ∧ RuntimeSpareRep middle returned limit)
    (applyMachine : ∀ returned : State,
      EvalApplicationEvlisReturnPost input.eval middle.eval (evalCondRun false before) returned function values environment →
      EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next →
      RuntimeSpareRep middle (evalApplyPrep3 returned) limit →
      ∃ applySteps out, BiosExecution applySteps (evalApplyPrep3 returned) out middle.eval.world current.eval.world secondEvents ∧
        ApplyProcedurePost middle.eval current.eval (evalApplyPrep3 returned) out result ∧ RuntimeSpareRep current out limit) :
    ∃ evlisSteps applySteps out, BiosExecution (10+((4+(evlisSteps+(3+applySteps)))+(23+23*(next-input.eval.data.next)))) before out
        input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval (runtimeCollect current heap next).eval before out root ∧
      RuntimeSpareRep (runtimeCollect current heap next) out limit ∧
      AssemblyConcrete.Eval readerContext printContext input (.cell address) environment
        (runtimeCollect current heap next) root (firstEvents++secondEvents) := by
  have dispatch := eval_runtime_application_dispatch_spare_bios rep cell notQuote notCond expressionWord forward loaded entry false
  let source := evalCondRun false before
  have post : EvalApplicationEntryPost input.eval before source function arguments := dispatch.2.1
  have sourceRep : RuntimeSpareRep input source limit := dispatch.2.2
  have sourceStack : source.regs .sp=before.regs .sp := post.frame.registers .sp (by decide) (by decide) (by decide)
  have sourceEnvironment : source.regs .dx=encodePtr environment :=
    (post.frame.registers .dx (by decide) (by decide) (by decide)).trans environmentWord
  have sourceUpper : (source.regs .sp).toNat+1<32768 := by rw [sourceStack]; exact upper
  have sourceGcStack : 516+4*(v.depth+1)≤(source.regs .sp).toNat := by rw [sourceStack]; exact gcStack
  have sourceGcSpare : limit+1+4+4*(v.depth+1)≤(source.regs .sp).toNat := by rw [sourceStack]; exact gcSpareFloor
  obtain ⟨evlisSteps,applySteps,out,continuationBios,continuationPost,outputRep⟩ :=
    eval_runtime_application_continuation_spare_bios sourceRep post.functionWord post.argumentWord sourceEnvironment
      post.functionBound post.argumentBound environmentBound post.code post.entry
      ((congrFun post.frame.segments .cs).trans cs) ((congrFun post.frame.segments .ss).trans ss)
      ((congrFun post.frame.segments .es).trans es)
      ((post.frame.registers .bx (by decide) (by decide) (by decide)).trans bx) (post.frame.direction.trans forward)
      sourceUpper valid value sourceGcStack capacity initialFields sourceGcSpare evlisEval applyEval profile evlisMachine applyMachine
  have combined := bios_execution_append dispatch.1 continuationBios
  exact ⟨evlisSteps,applySteps,out,by simpa only [List.nil_append] using combined,
    eval_application_entry_post_compose post continuationPost upper,outputRep,
    AssemblyConcrete.Eval.application cell notQuote notCond evlisEval applyEval profile⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_bios_of_callees
