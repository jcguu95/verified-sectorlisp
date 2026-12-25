import SectorLisp.X86.RuntimeStackRoom
import SectorLisp.X86.EvalApplyBridge
import SectorLisp.X86.EvalApplicationDispatch
import SectorLisp.X86.EvlisHeadBridge

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem actual_stack_twos (word : Word) :
    word-2-2=word-BitVec.ofNat 16 4 ∧
      word-2-2-2=word-BitVec.ofNat 16 6 ∧
      word-2-2-2-2=word-BitVec.ofNat 16 8 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    have bound := word.isLt
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega

/-- The actual typed general-application dispatch retains SP, so parent
resource room passes from Eval409 to the actual429 continuation unchanged. -/
theorem eval_application_dispatch_stack_room {semantic : RuntimeEvalState}
    {before entryState : State} {limit reserve : Nat} {function arguments : Ptr}
    (room : RuntimeStackRoom semantic before limit reserve)
    (post : EvalApplicationEntryPost semantic.eval before entryState function arguments) :
    RuntimeStackRoom semantic entryState limit reserve := by
  have stack := post.frame.registers .sp (by decide) (by decide) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [stack]
    exact room.lower
  · rw [stack]
    exact room.upper
  · rw [stack]
    exact room.spare
  · intro symbol car cdr defined
    rw [stack]
    exact room.atomic symbol car cdr defined

/-- Four actual PUSH/PUSH/PUSH/CALL instructions derive the Evlis entry
resource room. Its eight-byte decrement comes from the instruction frame;
no child SP equality is a theorem premise. -/
theorem eval_application_setup_stack_room {policy : StackPolicy} {input current : RuntimeEvalState}
    {before : State} {limit evlisReserve applyReserve : Nat} {result : Ptr}
    (room : RuntimeStackRoom input before limit (applicationStackReserve policy current result evlisReserve applyReserve)) :
    RuntimeStackRoom input (evalApplicationPrep4 before) limit evlisReserve := by
  have bounds := application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have stack : (evalApplicationPrep4 before).regs .sp=before.regs .sp-BitVec.ofNat 16 8 :=
    (eval_application_prep_frame before).1.trans (actual_stack_twos (before.regs .sp)).2.2
  exact runtime_stack_room_child room bounds.2.1 stack rfl

/-- The genuine Evlis return contract derives SPparent-6. Actual
XCHG/POP/CALL retains that SP; concrete Evlis derives the middle atomic map. -/
theorem eval_application_apply_stack_room {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : RuntimeEvalState} {before returned : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (applicationStackReserve policy current result evlisReserve applyReserve))
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values events)
    (post : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment) :
    RuntimeStackRoom middle (evalApplyPrep3 returned) limit applyReserve := by
  have bounds := application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have stack : (evalApplyPrep3 returned).regs .sp=before.regs .sp-BitVec.ofNat 16 6 :=
    (eval_apply_prep_frame returned).2.2.1.trans (post.stack.trans (actual_stack_twos (before.regs .sp)).2.1)
  exact runtime_stack_room_child room bounds.2.2.1 stack (evlis_atomic_fields evlisRun)

/-- The actual Apply return bridge supplies the GC440 stack contract.
Both child semantic runs derive its atomic map, and the policy's GC reserve
is covered at the true four-byte offset from the original429 entry. -/
theorem eval_application_gc_stack_room {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : RuntimeEvalState} {before gcEntry : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (room : RuntimeStackRoom input before limit (applicationStackReserve policy current result evlisReserve applyReserve))
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (post : EvalApplicationGcPre input.eval current.eval before gcEntry result environment) :
    RuntimeStackRoom current gcEntry limit (policy.gcReserve current result) := by
  have bounds := application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have stack := post.stack.trans (actual_stack_twos (before.regs .sp)).1
  exact runtime_stack_room_child room bounds.2.2.2 stack
    ((apply_atomic_fields applyRun).trans (evlis_atomic_fields evlisRun))

/-- Actual nonempty Evlis PUSH/MOV/CALL derives the head Eval resource room
at four bytes below its dispatch continuation, without assuming that entry SP. -/
theorem evlis_head_actual_stack_room {input : RuntimeEvalState} {before : State}
    {limit headReserve tailReserve : Nat}
    (room : RuntimeStackRoom input before limit (evlisStackReserve headReserve tailReserve)) :
    RuntimeStackRoom input (evlisPrep3 before) limit headReserve := by
  have bounds := evlis_stack_reserve_bounds headReserve tailReserve
  have stack := (evlis_prep_frame before).1.trans (actual_stack_twos (before.regs .sp)).1
  exact runtime_stack_room_child room bounds.2.1 stack rfl

/-- The proved head-return SPparent-2 and actual POP/PUSH/CALL decrement by2
produce the tail entry at SPparent-4. Full concrete head Eval supplies the
post-head atomic equality, so the parent's single resource floor suffices. -/
theorem evlis_tail_actual_stack_room {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned : State} {limit headReserve tailReserve : Nat}
    {head tail environment value : Ptr} {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (evlisStackReserve headReserve tailReserve))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value events)
    (post : EvlisHeadReturnPost input.eval middle.eval before returned tail value) :
    RuntimeStackRoom middle (evlisTailPrep3 returned) limit tailReserve := by
  have bounds := evlis_stack_reserve_bounds headReserve tailReserve
  have stack : (evlisTailPrep3 returned).regs .sp=before.regs .sp-BitVec.ofNat 16 4 := by
    rw [(evlis_tail_prep_frame returned).1,post.stack]
    exact (actual_stack_twos (before.regs .sp)).1
  exact runtime_stack_room_child room bounds.2.2 stack (eval_atomic_fields headRun)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_dispatch_stack_room
#print axioms SectorLisp.X86.eval_application_setup_stack_room
#print axioms SectorLisp.X86.eval_application_apply_stack_room
#print axioms SectorLisp.X86.eval_application_gc_stack_room
#print axioms SectorLisp.X86.evlis_head_actual_stack_room
#print axioms SectorLisp.X86.evlis_tail_actual_stack_room
