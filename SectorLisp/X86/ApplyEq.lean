import SectorLisp.X86.EqBuiltinTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem apply_eq_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem apply_eq_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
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

def applyEqRun (dispatchAuxiliary firstAuxiliary lastAuxiliary : Bool) (st : State) :=
  eqBuiltinTailRun firstAuxiliary lastAuxiliary (builtinHeader4 (applyDispatch dispatchAuxiliary st))

private structure ApplyEqHeaderPost (semantic : AssemblyLisp.EvalState) (before out : State) (symbol : Nat) (arguments p : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 260
  argumentsWord : out.regs .si = encodePtr arguments
  firstWord : out.regs .di = encodePtr p
  operatorWord : out.regs .ax = encodePtr (.atom symbol)
  frame : ApplyTailFrame semantic semantic before out

private theorem apply_eq_header {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments p tail : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .eq) (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧ ApplyEqHeaderPost semantic st (builtinHeader4 st) symbol arguments p ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inl kind)
  have notAtom : symbol ≠ 50 := by omega
  have header := builtin_header_execution rep first word (by omega) argumentsWord code entry
  obtain ⟨trace,outRep,outCode,ip,pWord,pBound,frame,exactTrace⟩ := header
  exact ⟨trace,⟨outRep,outCode,by simpa [notAtom] using ip,
    (frame.registers .si (by decide)).trans argumentsWord,pWord,
    (frame.registers .ax (by decide)).trans word,builtin_header_apply_tail_frame outRep code⟩,exactTrace⟩

/-- Complete twenty-one-step actual EQ Apply path. The current argument reads,
word XOR identity test and real caller return match the exact assembly EQ rule;
three logical auxiliary actions remain independently chosen. -/
theorem apply_eq_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .eq)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (upper : (st.regs .sp).toNat+1 <32768) (dispatchAuxiliary firstAuxiliary lastAuxiliary : Bool) :
    ArchitectureCore.Steps 21 st (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary st) (AssemblyLisp.eqResult p q) := by
  obtain ⟨lower,range⟩ := builtin_binary_kind_bounds (Or.inl kind)
  have dispatch := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry dispatchAuxiliary
  have header := apply_eq_header dispatch.representation first ((congrFun control.registers .ax).trans word)
    ((congrFun control.registers .si).trans argumentsWord) kind dispatch.code dispatchIp
  have upperHeader : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 <32768 := by
    rw [dispatch.stack]
    exact upper
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 <32768 := by
    rw [header.2.1.frame.stack]
    exact upperHeader
  have tail := eq_builtin_tail_execution header.2.1.representation first second kind header.2.1.operatorWord
    header.2.1.argumentsWord header.2.1.firstWord (header.2.1.frame.bx.trans ((congrFun control.registers .bx).trans bx))
    header.2.1.code header.2.1.entry upperTail firstAuxiliary lastAuxiliary
  exact ⟨apply_eq_append (apply_dispatch_steps code entry dispatchAuxiliary) (apply_eq_append header.1 tail.1),
    apply_tail_apply_post_compose dispatch (apply_tail_apply_post_compose header.2.1.frame tail.2 upperHeader) upper⟩

/-- Every observed complete EQ Apply trace satisfies the represented result and
original caller post, including noncanonical EQ tags and all admitted AF choices. -/
theorem apply_eq_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .eq)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (upper : (st.regs .sp).toNat+1 <32768) (actual : ArchitectureCore.Steps 21 st out) :
    ApplyProcedurePost semantic semantic st out (AssemblyLisp.eqResult p q) := by
  obtain ⟨lower,range⟩ := builtin_binary_kind_bounds (Or.inl kind)
  obtain ⟨middle,dispatchTrace,remainderTrace⟩ := apply_eq_split (n := 2) (m := 19) actual
  obtain ⟨dispatchAuxiliary,same⟩ := apply_dispatch_actual code entry dispatchTrace
  subst middle
  have dispatch := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry dispatchAuxiliary
  have header := apply_eq_header dispatch.representation first ((congrFun control.registers .ax).trans word)
    ((congrFun control.registers .si).trans argumentsWord) kind dispatch.code dispatchIp
  obtain ⟨headerOut,headerTrace,tailTrace⟩ := apply_eq_split (n := 4) (m := 15) remainderTrace
  have same := header.2.2 headerOut headerTrace
  subst headerOut
  have upperHeader : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 <32768 := by
    rw [dispatch.stack]
    exact upper
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 <32768 := by
    rw [header.2.1.frame.stack]
    exact upperHeader
  have tail := eq_builtin_tail_actual_post header.2.1.representation first second kind header.2.1.operatorWord
    header.2.1.argumentsWord header.2.1.firstWord (header.2.1.frame.bx.trans ((congrFun control.registers .bx).trans bx))
    header.2.1.code header.2.1.entry upperTail tailTrace
  exact apply_tail_apply_post_compose dispatch (apply_tail_apply_post_compose header.2.1.frame tail upperHeader) upper

/-- The fixed assembly EQ relation and full actual Apply execution use exactly
the same two current argument pointers and encoded-identity result. -/
theorem apply_eq_refinement {effects : AssemblyLisp.PrimitiveEffects} {semantic : AssemblyLisp.EvalState}
    {st : State} {symbol : Nat} {arguments p tail q rest environment : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .eq)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (upper : (st.regs .sp).toNat+1 <32768) (dispatchAuxiliary firstAuxiliary lastAuxiliary : Bool) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic (AssemblyLisp.eqResult p q) [] ∧
    ArchitectureCore.Steps 21 st (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary st) (AssemblyLisp.eqResult p q) :=
  ⟨.eq kind first second,apply_eq_execution rep first second kind word argumentsWord bx code entry upper dispatchAuxiliary firstAuxiliary lastAuxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_eq_execution
#print axioms SectorLisp.X86.apply_eq_actual_post
#print axioms SectorLisp.X86.apply_eq_refinement
