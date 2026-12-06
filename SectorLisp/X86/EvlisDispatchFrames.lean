import SectorLisp.X86.EvlisMachine
import SectorLisp.X86.EvlisFrames
import SectorLisp.X86.EvlisRemainder
import SectorLisp.X86.EvalTailFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evlis_dispatch_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem evlis_dispatch_split {n m : Nat} {before out : State}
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

/-- TEST/JZ retain the complete evaluator representation, original return
word and caller frame, while admitting every undefined TEST auxiliary bit. -/
theorem evlis_dispatch_tail_frame {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (auxiliary : Bool) :
    EvalTailFrame semantic semantic st (evlisDispatch auxiliary st) := by
  have frame := evlis_dispatch_frame auxiliary st
  have readonlyFrame : EvalReadOnly st (evlisDispatch auxiliary st) :=
    ⟨frame.memory,frame.segments,frame.registers,frame.direction,frame.interrupt,frame.trap⟩
  have code : RuntimeCodeLoaded (evlisDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  refine ⟨eval_readonly_memory rep readonlyFrame,code,congrFun frame.registers .sp,
    congrFun frame.registers .dx,congrFun frame.registers .bx,frame.segments,
    frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

/-- A proved continuation post after dispatch gives the original Evlis post.
The continuation must be realized separately by the actual machine induction. -/
theorem evlis_dispatch_post_compose {input output : AssemblyLisp.EvalState} {st out : State} {result : Ptr}
    (rep : EvalMemoryRep input st) (loaded : RuntimeCodeLoaded st) (auxiliary : Bool)
    (callee : EvlisProcedurePost input output (evlisDispatch auxiliary st) out result)
    (upper : (st.regs .sp).toNat+1 < 32768) : EvlisProcedurePost input output st out result :=
  eval_tail_post_compose (evlis_dispatch_tail_frame rep loaded auxiliary) callee upper

def EvlisNonemptySetupPost (semantic : AssemblyLisp.EvalState) (before out : State) (items head tail : Ptr) : Prop :=
  ∃ auxiliary, EvlisControlFrame before (evlisDispatch auxiliary before) ∧
    EvlisHeadPre semantic (evlisDispatch auxiliary before) out items head tail

/-- The complete actual non-NIL prefix is TEST/JZ followed by PUSH/MOV/CALL.
Bounded input identity derives the branch; the original fetch supplies the
saved tail and head argument. This ends at Eval409 and assumes no Eval result. -/
theorem evlis_nonempty_setup {semantic : AssemblyLisp.EvalState} {st : State} {items head tail : Ptr}
    (rep : EvalMemoryRep semantic st) (itemsCell : AssemblyLisp.fetch semantic items = some (head,tail))
    (itemsWord : st.regs .di = encodePtr items) (itemsBound : PtrInHeap semantic.data.next items)
    (nonNil : items ≠ .atom 0) (bx : st.regs .bx = 2)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 223)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    (∀ auxiliary, ArchitectureCore.Steps 5 st (evlisPrep3 (evlisDispatch auxiliary st)) ∧
      EvlisNonemptySetupPost semantic st (evlisPrep3 (evlisDispatch auxiliary st)) items head tail) ∧
    (∀ actual, ArchitectureCore.Steps 5 st actual → EvlisNonemptySetupPost semantic st actual items head tail) := by
  have nonzero : st.regs .di ≠ 0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective rep.heap.capacity itemsBound (show PtrInHeap semantic.data.next (.atom 0) from by change (0 : Nat) < 32768; decide)
    rw [show (0 : Word) = BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using itemsWord.symm.trans zero
  have continuation : ∀ auxiliary, ArchitectureCore.Steps 3 (evlisDispatch auxiliary st)
      (evlisPrep3 (evlisDispatch auxiliary st)) ∧
      EvlisHeadPre semantic (evlisDispatch auxiliary st) (evlisPrep3 (evlisDispatch auxiliary st)) items head tail ∧
      (∀ actual, ArchitectureCore.Steps 3 (evlisDispatch auxiliary st) actual →
        EvlisHeadPre semantic (evlisDispatch auxiliary st) actual items head tail) := by
    intro auxiliary
    have frame := evlis_dispatch_frame auxiliary st
    have transfer := evlis_dispatch_tail_frame rep loaded auxiliary
    have zeroFalse : (evlisTest auxiliary st).flags.zero = false := by
      cases flag : (evlisTest auxiliary st).flags.zero with
      | false => rfl
      | true => exact False.elim (nonzero ((evlis_test_zero auxiliary st).mp flag))
    have target : (evlisDispatch auxiliary st).ip = 227 := by
      rw [evlis_dispatch_ip auxiliary entry,zeroFalse]
      rfl
    exact evlis_head_entry transfer.representation itemsCell
      ((congrFun frame.registers .di).trans itemsWord) ((congrFun frame.registers .bx).trans bx)
      transfer.code target ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      (by rw [congrFun frame.registers .sp]; exact lower) (by rw [congrFun frame.registers .sp]; exact upper)
      (by rw [congrFun frame.registers .sp]; exact atomicBelow)
  constructor
  · intro auxiliary
    have run := continuation auxiliary
    exact ⟨evlis_dispatch_append (evlis_dispatch_steps loaded entry auxiliary) run.1,
      auxiliary,evlis_dispatch_frame auxiliary st,run.2.1⟩
  · intro actual observed
    obtain ⟨middle,prefixRun,suffixRun⟩ := evlis_dispatch_split (n := 2) (m := 3) observed
    obtain ⟨auxiliary,same⟩ := evlis_dispatch_actual loaded entry prefixRun
    cases same
    exact ⟨auxiliary,evlis_dispatch_frame auxiliary st,(continuation auxiliary).2.2 actual suffixRun⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_dispatch_tail_frame
#print axioms SectorLisp.X86.evlis_dispatch_post_compose
#print axioms SectorLisp.X86.evlis_nonempty_setup
