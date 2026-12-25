import SectorLisp.X86.RuntimeChildCallEntry
import SectorLisp.X86.EvalRuntimeApplicationHeapBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem uniform_application_eight (word : Word) :
    word-2-2-2-2=word-BitVec.ofNat 16 8 := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
  omega

/-- A typed actual application prefix supplies uniform Evlis223 input.
Its four real saved words derive the eight-byte resource decrement, even for
an entry recovered from an observed trace; no uniform child entry is assumed. -/
theorem application_evlis_post_runtime_call_entry {policy : StackPolicy}
    {input current : RuntimeEvalState} {before evlisEntry : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment result : Ptr}
    (parent : RuntimeCallPre input before limit
      (applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (rep : RuntimeSpareRep input evlisEntry limit)
    (post : EvalApplicationEvlisPre input.eval before evlisEntry function arguments environment) :
    RuntimeEvlisEntry input evlisEntry limit evlisReserve arguments environment := by
  have stack := post.stack.trans (uniform_application_eight (before.regs .sp))
  have room : RuntimeStackRoom input evlisEntry limit evlisReserve :=
    runtime_stack_room_child parent.room
      (application_stack_reserve_bounds policy current result evlisReserve applyReserve).2.1 stack rfl
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.arguments,post.argumentsBound⟩

/-- The genuine Evlis return plus actual XCHG/POP/CALL supplies uniform
Apply334 input. Shared parent room derives SPparent-minus6 resources through
full Evlis atomic preservation; actual typed posts supply function, values,
environment bounds and all control fields in the post-Evlis state. -/
theorem application_apply_post_runtime_call_entry {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : RuntimeEvalState} {before returned : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr} {events : List BiosEvent}
    (parent : RuntimeCallPre input before limit
      (applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values events)
    (rep : RuntimeSpareRep middle (evalApplyPrep3 returned) limit)
    (returnedPost : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment)
    (post : EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next) :
    RuntimeApplyEntry middle (evalApplyPrep3 returned) limit applyReserve function values environment := by
  have room := eval_application_apply_stack_room parent.room evlisRun returnedPost
  have segments := post.segments.trans returnedPost.segments
  have bx := post.bx.trans returnedPost.bx
  have direction := (congrArg (fun flags => flags.direction) post.flags).trans returnedPost.direction
  have common : RuntimeCallPre middle (evalApplyPrep3 returned) limit applyReserve environment :=
    ⟨rep,post.code,(congrFun segments .cs).trans parent.cs,(congrFun segments .ss).trans parent.ss,
      (congrFun segments .es).trans parent.es,bx.trans parent.bx,direction.trans parent.direction,room,
      post.environmentWord,post.environmentBound⟩
  exact ⟨common,post.entry,post.functionWord,post.functionBound,post.valuesWord,post.valuesBound⟩

/-- Complete actual Eval409 application from uniform Evlis/Apply machine
IHs, initial valid heap/atomic facts and explicit GC tree resource bounds.
The real ten-instruction dispatch constructs the429 common input; actual
callee prefixes construct both uniform child entries. Initial heap invariants
and full concrete semantics derive pre-GC validity/result representation.
The real GC then returns the original caller with exact BIOS events and full
runtime/spare representation. Recursive IHs remain mutual-proof obligations. -/
theorem eval_uniform_runtime_application_bios_of_callees {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : RuntimeEvalState} {before : State}
    {limit address evlisReserve applyReserve : Nat} {function arguments values environment result root : Ptr}
    {firstEvents secondEvents : List BiosEvent} {heap : Heap} {next : Nat}
    (parent : RuntimeEvalEntry input before limit
      (applicationStackReserve policy current result evlisReserve applyReserve) (.cell address) environment)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (initialValid : Lisp.Valid input.eval.data)
    (initialAtomic : AssemblyLisp.AtomicFieldsBelow input.eval.data.next input.eval)
    (initialFieldBytes : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<input.finish+1)
    (gcTrees : ∀ tree, Represents current.eval.data.heap result tree →
      516+4*(tree.depth+1)≤(before.regs .sp).toNat ∧
      current.eval.data.next+tree.cells<8192 ∧
      limit+1+4+4*(tree.depth+1)≤(before.regs .sp).toNat)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result heap next root)
    (evlisMachine : ∀ evlisEntry : State,
      RuntimeEvlisEntry input evlisEntry limit evlisReserve arguments environment →
      ∃ evlisSteps returned, BiosExecution evlisSteps evlisEntry returned input.eval.world middle.eval.world firstEvents ∧
        EvlisProcedurePost input.eval middle.eval evlisEntry returned values ∧ RuntimeSpareRep middle returned limit)
    (applyMachine : ∀ applyEntry : State,
      RuntimeApplyEntry middle applyEntry limit applyReserve function values environment →
      ∃ applySteps out, BiosExecution applySteps applyEntry out middle.eval.world current.eval.world secondEvents ∧
        ApplyProcedurePost middle.eval current.eval applyEntry out result ∧ RuntimeSpareRep current out limit) :
    ∃ evlisSteps applySteps out, BiosExecution (10+((4+(evlisSteps+(3+applySteps)))+(23+23*(next-input.eval.data.next)))) before out
        input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval (runtimeCollect current heap next).eval before out root ∧
      RuntimeSpareRep (runtimeCollect current heap next) out limit ∧
      AssemblyConcrete.Eval readerContext printContext input (.cell address) environment
        (runtimeCollect current heap next) root (firstEvents++secondEvents) := by
  have dispatch := eval_runtime_application_dispatch_spare_bios parent.representation cell notQuote notCond
    parent.expressionWord parent.direction parent.code parent.entry false
  have post := dispatch.2.1
  have room := eval_application_dispatch_stack_room parent.room post
  have dispatchParent := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatch.2.2 room post.code
    post.frame.segments (post.frame.registers .bx (by decide) (by decide) (by decide)) post.frame.direction
    (post.frame.registers .dx (by decide) (by decide) (by decide))
  apply eval_runtime_application_bios_of_initial_heap parent.representation cell notQuote notCond parent.expressionWord
    parent.environmentWord parent.environmentBound parent.code parent.entry parent.cs parent.ss parent.es parent.bx
    parent.direction parent.room.upper initialValid initialAtomic initialFieldBytes gcTrees evlisRun applyRun profile
  · intro evlisEntry actualPost actualRep
    exact evlisMachine evlisEntry (application_evlis_post_runtime_call_entry dispatchParent actualRep actualPost)
  · intro returned actualReturn actualPost actualRep
    exact applyMachine (evalApplyPrep3 returned)
      (application_apply_post_runtime_call_entry dispatchParent evlisRun actualRep actualReturn actualPost)

end SectorLisp.X86

#print axioms SectorLisp.X86.application_evlis_post_runtime_call_entry
#print axioms SectorLisp.X86.application_apply_post_runtime_call_entry
#print axioms SectorLisp.X86.eval_uniform_runtime_application_bios_of_callees
