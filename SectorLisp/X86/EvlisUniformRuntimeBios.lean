import SectorLisp.X86.RuntimeTailCallEntry
import SectorLisp.X86.EvlisConcreteAtomicSpareBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem evlis_uniform_twos (word : Word) : word-2-2=word-BitVec.ofNat 16 4 := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have two : (2 : Word).toNat = 2 := by decide
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
  omega

/-- Any actual typed head prefix, including the one recovered from an
observed trace, supplies the uniform Eval input. Its real stack post derives
the four-byte decrement rather than assuming a uniform child entry. -/
theorem evlis_head_post_runtime_call_entry {semantic : RuntimeEvalState} {before headEntry : State}
    {limit headReserve tailReserve : Nat} {items head tail environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (evlisStackReserve headReserve tailReserve) environment)
    (rep : RuntimeSpareRep semantic headEntry limit)
    (post : EvlisHeadPre semantic.eval before headEntry items head tail) :
    RuntimeEvalEntry semantic headEntry limit headReserve head environment := by
  have stack := post.stack.trans (evlis_uniform_twos (before.regs .sp))
  have room : RuntimeStackRoom semantic headEntry limit headReserve :=
    runtime_stack_room_child parent.room (evlis_stack_reserve_bounds headReserve tailReserve).2.1 stack rfl
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.expression,post.expressionBound⟩

/-- Head Eval's true return and the real POP/PUSH/CALL prefix supply uniform
recursive Evlis input. The argument is the original saved tail, now bounded
in the post-head heap; names, cache, BIOS world and spare RAM are post-head.
Original environment liveness follows from the actual head heap-order post. -/
theorem evlis_tail_runtime_call_entry {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned : State} {limit headReserve tailReserve : Nat}
    {head tail environment value : Ptr} {events : List BiosEvent}
    (parent : RuntimeCallPre input before limit (evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value events)
    (rep : RuntimeSpareRep middle (evlisTailPrep3 returned) limit)
    (post : EvlisHeadReturnPost input.eval middle.eval before returned tail value)
    (tailPost : EvlisTailPre middle.eval returned (evlisTailPrep3 returned) tail value) :
    RuntimeEvlisEntry middle (evlisTailPrep3 returned) limit tailReserve tail environment := by
  have room := evlis_tail_actual_stack_room parent.room headRun post
  have segments := tailPost.segments.trans post.segments
  have bx := tailPost.bx.trans post.bx
  have direction := (congrArg (fun flags => flags.direction) tailPost.flags).trans post.direction
  have environmentWord := tailPost.environment.trans (post.environment.trans parent.environmentWord)
  have environmentBound := ptrInHeap_mono post.heapOrder parent.environmentBound
  have common : RuntimeCallPre middle (evlisTailPrep3 returned) limit tailReserve environment :=
    ⟨rep,tailPost.code,(congrFun segments .cs).trans parent.cs,
      (congrFun segments .ss).trans parent.ss,(congrFun segments .es).trans parent.es,
      bx.trans parent.bx,direction.trans parent.direction,room,environmentWord,environmentBound⟩
  exact ⟨common,tailPost.entry,tailPost.items,tailPost.tailBound⟩

/-- Complete nonempty Evlis223 machine path from uniform recursive Eval/Evlis
machine induction hypotheses. Both actual calls construct their uniform
inputs from decoded prefix/return posts. Initial shared stack/spare room and
full concrete head semantics discharge the local floors; final allocation
capacity remains an explicit resource condition. This is a composition step
for the eventual mutual theorem, not a proof of the two recursive IHs. -/
theorem evlis_uniform_runtime_cons_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle final : RuntimeEvalState}
    {before : State} {limit headReserve tailReserve : Nat}
    {items head tail environment headValue tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit (evlisStackReserve headReserve tailReserve) items environment)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (capacity : final.eval.data.next+1<8192)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle headValue firstEvents)
    (tailRun : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (headMachine : ∀ headEntry : State,
      RuntimeEvalEntry input headEntry limit headReserve head environment →
      ∃ headSteps headReturned, BiosExecution headSteps headEntry headReturned
        input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval headEntry headReturned headValue ∧
        RuntimeSpareRep middle headReturned limit)
    (tailMachine : ∀ tailEntry : State,
      RuntimeEvlisEntry middle tailEntry limit tailReserve tail environment →
      ∃ tailSteps tailReturned, BiosExecution tailSteps tailEntry tailReturned
        middle.eval.world final.eval.world secondEvents ∧
        EvlisProcedurePost middle.eval final.eval tailEntry tailReturned tailValues ∧
        RuntimeSpareRep final tailReturned limit) :
    ∃ headSteps tailSteps out, BiosExecution (2+(3+(headSteps+(3+(tailSteps+7))))) before out
        input.eval.world final.eval.world (firstEvents++secondEvents) ∧
      EvlisProcedurePost input.eval (runtimeAlloc final headValue tailValues).eval before out (.cell final.eval.data.next) ∧
      RuntimeSpareRep (runtimeAlloc final headValue tailValues) out limit ∧
      AssemblyConcrete.Evlis readerContext printContext input items environment (runtimeAlloc final headValue tailValues)
        (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  have bounds := evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have transfer := evlis_dispatch_tail_frame parent.representation.runtime.evaluation parent.code false
  have frame := evlis_dispatch_frame false before
  have dispatchRep := runtime_spare_readonly_rep parent.representation transfer.representation frame.memory frame.segments
  have stack : (evlisDispatch false before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using transfer.stack
  have dispatchRoom : RuntimeStackRoom input (evlisDispatch false before) limit
      (evlisStackReserve headReserve tailReserve) :=
    runtime_stack_room_child parent.room (by simp) stack rfl
  have dispatchParent := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatchRep dispatchRoom
    transfer.code transfer.segments transfer.bx transfer.direction transfer.environment
  apply evlis_concrete_runtime_cons_bios_of_callees parent.representation itemsCell parent.argumentsBound nonNil
    parent.argumentsWord parent.bx parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper
    floor.2.2 floor.2.1 capacity headRun tailRun
  · intro headEntry actualPost actualRep
    exact headMachine headEntry (evlis_head_post_runtime_call_entry dispatchParent actualRep actualPost)
  · intro headReturned actualReturn actualTail actualRep
    exact tailMachine (evlisTailPrep3 headReturned)
      (evlis_tail_runtime_call_entry dispatchParent headRun actualRep actualReturn actualTail)

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_head_post_runtime_call_entry
#print axioms SectorLisp.X86.evlis_tail_runtime_call_entry
#print axioms SectorLisp.X86.evlis_uniform_runtime_cons_bios_of_callees
