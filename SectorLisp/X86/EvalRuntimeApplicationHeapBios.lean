import SectorLisp.X86.EvalRuntimeApplicationBios
import SectorLisp.AssemblyConcreteHeapInvariant

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual409 application case now derives the pre-GC valid heap and
represented result tree from the initial heap and full concrete child semantics.
The universal tree-size/depth premise is a resource bound, not an assumed
machine endpoint or represented result. Primitive heap laws are proved inside
the semantic invariant. Genuine Evlis/Apply machine IHs remain explicit. -/
theorem eval_runtime_application_bios_of_initial_heap {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle current : RuntimeEvalState}
    {before : State} {limit address : Nat} {function arguments values environment result root : Ptr}
    {firstEvents secondEvents : List BiosEvent} {heap : Heap} {next : Nat}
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
    (initialValid : Lisp.Valid input.eval.data)
    (initialAtomic : AssemblyLisp.AtomicFieldsBelow input.eval.data.next input.eval)
    (initialFieldBytes : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<input.finish+1)
    (gcTrees : ∀ tree, Represents current.eval.data.heap result tree →
      516+4*(tree.depth+1)≤(before.regs .sp).toNat ∧
      current.eval.data.next+tree.cells<8192 ∧
      limit+1+4+4*(tree.depth+1)≤(before.regs .sp).toNat)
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
  have expressionLive : OldPtr input.eval.data.next (.cell address) :=
    rep.runtime.evaluation.heap.domain address function arguments cell
  have environmentLive : OldPtr input.eval.data.next environment := by
    cases environment with
    | atom symbol => trivial
    | cell address => exact environmentBound
  obtain ⟨currentValid,kept,resultLive,currentBelow,currentEnvironment,currentInitialFields,tree⟩ :=
    AssemblyConcrete.application_pre_gc_invariant cell evlisEval applyEval initialValid expressionLive environmentLive
      (Nat.le_refl input.eval.data.next) initialAtomic
  obtain ⟨v,value⟩ := tree
  have room := gcTrees v value
  have initialFields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<input.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr := by
    intro symbol car cdr defined
    exact ⟨initialFieldBytes symbol car cdr defined,initialAtomic symbol car cdr defined⟩
  exact eval_runtime_application_bios_of_callees rep cell notQuote notCond expressionWord environmentWord environmentBound
    loaded entry cs ss es bx forward upper currentValid value room.1 room.2.1 initialFields room.2.2
    evlisEval applyEval profile evlisMachine applyMachine

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_bios_of_initial_heap
