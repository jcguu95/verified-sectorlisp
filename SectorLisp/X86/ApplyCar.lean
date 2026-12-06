import SectorLisp.X86.CarBuiltinTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem apply_car_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem apply_car_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixTrace,suffix⟩ := ih tail
      exact ⟨middle,.succ first prefixTrace,suffix⟩

def applyCarRun (dispatchAuxiliary : Bool) (st : State) :=
  carBuiltinTailRun (builtinHeader4 (applyDispatch dispatchAuxiliary st))

private structure ApplyCarHeaderPost (semantic : AssemblyLisp.EvalState) (before out : State) (first : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 260
  argumentWord : out.regs .di = encodePtr first
  argumentBound : PtrInHeap semantic.data.next first
  operatorWord : out.regs .ax = 34
  frame : ApplyTailFrame semantic semantic before out

private theorem apply_car_header {semantic : AssemblyLisp.EvalState} {st : State} {arguments first rest : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (operatorWord : st.regs .ax = 34) (argumentWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧ ApplyCarHeaderPost semantic st (builtinHeader4 st) first ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  have execution := builtin_header_execution rep cell (symbol := 34) operatorWord (by decide) argumentWord code entry
  obtain ⟨trace,repOut,codeOut,ip,word,bound,frame,exactTrace⟩ := execution
  exact ⟨trace,⟨repOut,codeOut,by simpa using ip,word,bound,
    (frame.registers .ax (by decide)).trans operatorWord,builtin_header_apply_tail_frame repOut code⟩,exactTrace⟩

/-- Complete CAR Apply: TEST/JNS2, builtin header4, comparisons6 and
MOV/RET2. Actual first-argument and CAR reads use the same represented heap;
the original caller return survives every comparison and is read by RET. -/
theorem apply_car_execution {semantic : AssemblyLisp.EvalState} {st : State} {arguments first rest value other : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (value,other))
    (operatorWord : st.regs .ax = 34) (argumentWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (dispatchAuxiliary : Bool) :
    ArchitectureCore.Steps 14 st (applyCarRun dispatchAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyCarRun dispatchAuxiliary st) value := by
  have dispatchFrame := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip (symbol := 34) operatorWord (by decide) entry dispatchAuxiliary
  have header := apply_car_header dispatchFrame.representation cell
    ((congrFun control.registers .ax).trans operatorWord) ((congrFun control.registers .si).trans argumentWord)
    dispatchFrame.code dispatchIp
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 < 32768 := by
    rw [header.2.1.frame.stack,dispatchFrame.stack]
    exact upper
  have tail := car_builtin_tail_execution header.2.1.representation firstCell
    header.2.1.argumentWord header.2.1.operatorWord header.2.1.code header.2.1.entry upperTail
  have upperMiddle : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [dispatchFrame.stack]
    exact upper
  have middlePost := apply_tail_apply_post_compose header.2.1.frame tail.2 upperMiddle
  exact ⟨apply_car_append (apply_dispatch_steps code entry dispatchAuxiliary) (apply_car_append header.1 tail.1),
    apply_tail_apply_post_compose dispatchFrame middlePost upper⟩

/-- Every observed complete fourteen-step CAR trace meets the semantic
return contract, for either independently observed Apply TEST AF. -/
theorem apply_car_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {arguments first rest value other : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (value,other))
    (operatorWord : st.regs .ax = 34) (argumentWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (actual : ArchitectureCore.Steps 14 st out) :
    ApplyProcedurePost semantic semantic st out value := by
  obtain ⟨middle,dispatchTrace,remainderTrace⟩ := apply_car_split (n := 2) (m := 12) actual
  obtain ⟨dispatchAuxiliary,same⟩ := apply_dispatch_actual code entry dispatchTrace
  subst middle
  have dispatchFrame := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip (symbol := 34) operatorWord (by decide) entry dispatchAuxiliary
  have header := apply_car_header dispatchFrame.representation cell
    ((congrFun control.registers .ax).trans operatorWord) ((congrFun control.registers .si).trans argumentWord)
    dispatchFrame.code dispatchIp
  obtain ⟨headerOut,headerTrace,tailTrace⟩ := apply_car_split (n := 4) (m := 8) remainderTrace
  have same := header.2.2 headerOut headerTrace
  subst headerOut
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 < 32768 := by
    rw [header.2.1.frame.stack,dispatchFrame.stack]
    exact upper
  have tail := car_builtin_tail_actual_post header.2.1.representation firstCell
    header.2.1.argumentWord header.2.1.operatorWord header.2.1.code header.2.1.entry upperTail tailTrace
  have upperMiddle : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [dispatchFrame.stack]
    exact upper
  exact apply_tail_apply_post_compose dispatchFrame
    (apply_tail_apply_post_compose header.2.1.frame tail upperMiddle) upper

/-- The exact assembly CAR rule matches the complete actual Apply path,
including both represented word reads. Remaining builtin cases and mutual
evaluator induction are separate obligations. -/
theorem apply_car_refinement {effects : AssemblyLisp.PrimitiveEffects} {semantic : AssemblyLisp.EvalState}
    {st : State} {arguments first rest value other environment : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (value,other))
    (operatorWord : st.regs .ax = 34) (argumentWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (dispatchAuxiliary : Bool) :
    AssemblyLisp.Apply effects semantic (.atom 34) arguments environment semantic value [] ∧
    ArchitectureCore.Steps 14 st (applyCarRun dispatchAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyCarRun dispatchAuxiliary st) value :=
  ⟨.car (by decide) cell firstCell,apply_car_execution rep cell firstCell operatorWord argumentWord code entry upper dispatchAuxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_car_execution
#print axioms SectorLisp.X86.apply_car_actual_post
#print axioms SectorLisp.X86.apply_car_refinement
