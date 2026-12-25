import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.RuntimeStackRoom

namespace SectorLisp.X86

open AssemblyConcrete

/-- Common input contract for the four actual recursive procedures. Cache
and BIOS world belong to the represented semantic state. DX is the caller
environment at entry, not a global pending-byte or post-Apply invariant.
Firmware preservation and semantic resource adequacy remain separate. -/
structure RuntimeCallPre (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (environment : Ptr) : Prop where
  representation : RuntimeSpareRep semantic machine limit
  code : RuntimeCodeLoaded machine
  cs : machine.segments .cs=0x7c0
  ss : machine.segments .ss=0x7c0
  es : machine.segments .es=0x7c0
  bx : machine.regs .bx=2
  direction : machine.flags.direction=false
  room : RuntimeStackRoom semantic machine limit reserve
  environmentWord : machine.regs .dx=encodePtr environment
  environmentBound : PtrInHeap semantic.eval.data.next environment

structure RuntimeEvalEntry (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (expression environment : Ptr)
    extends RuntimeCallPre semantic machine limit reserve environment : Prop where
  entry : machine.ip=409
  expressionWord : machine.regs .ax=encodePtr expression
  expressionBound : PtrInHeap semantic.eval.data.next expression

structure RuntimeEvlisEntry (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (arguments environment : Ptr)
    extends RuntimeCallPre semantic machine limit reserve environment : Prop where
  entry : machine.ip=223
  argumentsWord : machine.regs .di=encodePtr arguments
  argumentsBound : PtrInHeap semantic.eval.data.next arguments

structure RuntimeEvconEntry (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (clauses environment : Ptr)
    extends RuntimeCallPre semantic machine limit reserve environment : Prop where
  entry : machine.ip=390
  clausesWord : machine.regs .di=encodePtr clauses
  clausesBound : PtrInHeap semantic.eval.data.next clauses

structure RuntimeApplyEntry (semantic : RuntimeEvalState) (machine : State)
    (limit reserve : Nat) (function arguments environment : Ptr)
    extends RuntimeCallPre semantic machine limit reserve environment : Prop where
  entry : machine.ip=334
  functionWord : machine.regs .ax=encodePtr function
  functionBound : PtrInHeap semantic.eval.data.next function
  argumentsWord : machine.regs .si=encodePtr arguments
  argumentsBound : PtrInHeap semantic.eval.data.next arguments

/-- Existing actual representation and resource proofs plus the true control
frame reconstruct the common entry contract. This composition theorem does
not infer the represented output or a machine trace from desired behavior. -/
theorem runtime_call_pre_control_frame {semantic : RuntimeEvalState} {before out : State}
    {limit parentReserve childReserve : Nat} {environment : Ptr}
    (parent : RuntimeCallPre semantic before limit parentReserve environment)
    (rep : RuntimeSpareRep semantic out limit) (room : RuntimeStackRoom semantic out limit childReserve)
    (code : RuntimeCodeLoaded out) (segments : out.segments=before.segments)
    (bx : out.regs .bx=before.regs .bx) (direction : out.flags.direction=before.flags.direction)
    (environmentWord : out.regs .dx=before.regs .dx) :
    RuntimeCallPre semantic out limit childReserve environment :=
  ⟨rep,code,(congrFun segments .cs).trans parent.cs,(congrFun segments .ss).trans parent.ss,
    (congrFun segments .es).trans parent.es,bx.trans parent.bx,direction.trans parent.direction,room,
    environmentWord.trans parent.environmentWord,parent.environmentBound⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_call_pre_control_frame
