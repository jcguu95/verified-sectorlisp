import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.EvalActualStackRoom
import SectorLisp.X86.TailActualStackRoom

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual nonempty Evlis head prefix supplies a uniform Eval409 entry.
Stack room is derived from the real prefix; the existing prefix's full spare
representation and typed fields are retained without another entry oracle. -/
theorem evlis_head_runtime_call_entry {semantic : RuntimeEvalState} {before : State}
    {limit headReserve tailReserve : Nat} {items head tail environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (evlisStackReserve headReserve tailReserve) environment)
    (rep : RuntimeSpareRep semantic (evlisPrep3 before) limit)
    (post : EvlisHeadPre semantic.eval before (evlisPrep3 before) items head tail) :
    RuntimeEvalEntry semantic (evlisPrep3 before) limit headReserve head environment := by
  have room := evlis_head_actual_stack_room parent.room
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.expression,post.expressionBound⟩

/-- Predicate's real PUSH/MOV/LODSW/CALL contract supplies the same uniform
Eval409 entry type, with its actual four-byte resource decrement discharged. -/
theorem evcon_predicate_runtime_call_entry {semantic : RuntimeEvalState} {before : State}
    {limit predicateReserve continuationReserve : Nat} {clauses test environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (evconStackReserve predicateReserve continuationReserve) environment)
    (rep : RuntimeSpareRep semantic (evconPrep4 before) limit)
    (post : EvconPredicatePre semantic.eval before (evconPrep4 before) clauses test) :
    RuntimeEvalEntry semantic (evconPrep4 before) limit predicateReserve test environment := by
  have room := evcon_predicate_actual_stack_room parent.room
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.predicate,post.predicateBound⟩

/-- General application derives uniform Evlis223 input from the actual
four-store prefix, including represented names/spare and unchanged environment.
The eight-byte decrement follows from actual setup, not a child-SP premise. -/
theorem eval_application_evlis_runtime_call_entry {policy : StackPolicy}
    {semantic current : RuntimeEvalState} {before : State} {limit evlisReserve applyReserve : Nat}
    {function arguments environment result : Ptr}
    (parent : RuntimeCallPre semantic before limit
      (applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (rep : RuntimeSpareRep semantic (evalApplicationPrep4 before) limit)
    (post : EvalApplicationEvlisPre semantic.eval before (evalApplicationPrep4 before) function arguments environment) :
    RuntimeEvlisEntry semantic (evalApplicationPrep4 before) limit evlisReserve arguments environment := by
  have room := eval_application_setup_stack_room parent.room
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.arguments,post.argumentsBound⟩

/-- The actual XCHG/POP/CALL continuation supplies uniform Apply334 input.
Its unchanged SP transports any covered reserve; the typed AX/SI/DX values
come from the original actual saved-function and argument contracts. -/
theorem eval_application_apply_runtime_call_entry {semantic : RuntimeEvalState} {returned : State}
    {limit parentReserve applyReserve mark : Nat} {function values environment : Ptr}
    (parent : RuntimeCallPre semantic returned limit parentReserve environment)
    (covered : applyReserve≤parentReserve)
    (rep : RuntimeSpareRep semantic (evalApplyPrep3 returned) limit)
    (post : EvalApplyPre semantic.eval returned (evalApplyPrep3 returned) function values environment mark) :
    RuntimeApplyEntry semantic (evalApplyPrep3 returned) limit applyReserve function values environment := by
  have stack : (evalApplyPrep3 returned).regs .sp=returned.regs .sp-BitVec.ofNat 16 0 := by
    simpa using post.stack
  have room : RuntimeStackRoom semantic (evalApplyPrep3 returned) limit applyReserve :=
    runtime_stack_room_child parent.room (by simpa only [Nat.zero_add] using covered) stack rfl
  have environmentWord : (evalApplyPrep3 returned).regs .dx=returned.regs .dx :=
    post.environmentWord.trans parent.environmentWord.symm
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) environmentWord
  exact ⟨common,post.entry,post.functionWord,post.functionBound,post.valuesWord,post.valuesBound⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_head_runtime_call_entry
#print axioms SectorLisp.X86.evcon_predicate_runtime_call_entry
#print axioms SectorLisp.X86.eval_application_evlis_runtime_call_entry
#print axioms SectorLisp.X86.eval_application_apply_runtime_call_entry
