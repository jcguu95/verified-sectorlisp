import SectorLisp.X86.CdrBuiltinTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem apply_cdr_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem apply_cdr_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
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

def applyCdrRun (dispatchAuxiliary : Bool) (st : State) :=
  cdrBuiltinTailRun (builtinHeader4 (applyDispatch dispatchAuxiliary st))

private structure ApplyCdrHeaderPost (semantic : AssemblyLisp.EvalState) (before out : State) (symbol : Nat) (first : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 260
  argumentWord : out.regs .di = encodePtr first
  argumentBound : PtrInHeap semantic.data.next first
  operatorWord : out.regs .ax = encodePtr (.atom symbol)
  frame : ApplyTailFrame semantic semantic before out

private theorem apply_cdr_header {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments first rest : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (operatorWord : st.regs .ax = encodePtr (.atom symbol)) (argumentWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .cdr)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧ ApplyCdrHeaderPost semantic st (builtinHeader4 st) symbol first ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  have low := (builtin_cdr_kind_bounds kind).1
  have bounded : symbol ≤ 50 := by omega
  have notAtom : symbol ≠ 50 := by omega
  have execution := builtin_header_execution rep cell (symbol := symbol) operatorWord bounded argumentWord code entry
  obtain ⟨trace,repOut,codeOut,ip,word,bound,frame,exactTrace⟩ := execution
  exact ⟨trace,⟨repOut,codeOut,by simpa [notAtom] using ip,word,bound,
    (frame.registers .ax (by decide)).trans operatorWord,builtin_header_apply_tail_frame repOut code⟩,exactTrace⟩

/-- Complete CDR Apply: TEST/JNS2, builtin header4, comparisons8 and
SCASW/MOV/RET3. The semantic CDR dispatch supplies its entire actual interval,
including noncanonical tags. DF0 and original caller return remain explicit. -/
theorem apply_cdr_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments first rest value other : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (other,value))
    (operatorWord : st.regs .ax = encodePtr (.atom symbol)) (argumentWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .cdr) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (dispatchAuxiliary : Bool) :
    ArchitectureCore.Steps 17 st (applyCdrRun dispatchAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyCdrRun dispatchAuxiliary st) value := by
  have dispatchFrame := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip (symbol := symbol) operatorWord (by have low := (builtin_cdr_kind_bounds kind).1; omega) entry dispatchAuxiliary
  have header := apply_cdr_header dispatchFrame.representation cell
    ((congrFun control.registers .ax).trans operatorWord) ((congrFun control.registers .si).trans argumentWord)
    kind dispatchFrame.code dispatchIp
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 < 32768 := by
    rw [header.2.1.frame.stack,dispatchFrame.stack]
    exact upper
  have tail := cdr_builtin_tail_execution header.2.1.representation firstCell
    header.2.1.argumentWord header.2.1.operatorWord kind
    (header.2.1.frame.direction.trans (dispatchFrame.direction.trans forward))
    header.2.1.code header.2.1.entry upperTail
  have upperMiddle : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [dispatchFrame.stack]
    exact upper
  have middlePost := apply_tail_apply_post_compose header.2.1.frame tail.2 upperMiddle
  exact ⟨apply_cdr_append (apply_dispatch_steps code entry dispatchAuxiliary) (apply_cdr_append header.1 tail.1),
    apply_tail_apply_post_compose dispatchFrame middlePost upper⟩

/-- Every observed seventeen-step CDR Apply trace meets the original caller
and represented-result contract, for either actual Apply TEST AF. -/
theorem apply_cdr_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {arguments first rest value other : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (other,value))
    (operatorWord : st.regs .ax = encodePtr (.atom symbol)) (argumentWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .cdr) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (actual : ArchitectureCore.Steps 17 st out) :
    ApplyProcedurePost semantic semantic st out value := by
  obtain ⟨middle,dispatchTrace,remainderTrace⟩ := apply_cdr_split (n := 2) (m := 15) actual
  obtain ⟨dispatchAuxiliary,same⟩ := apply_dispatch_actual code entry dispatchTrace
  subst middle
  have dispatchFrame := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip (symbol := symbol) operatorWord (by have low := (builtin_cdr_kind_bounds kind).1; omega) entry dispatchAuxiliary
  have header := apply_cdr_header dispatchFrame.representation cell
    ((congrFun control.registers .ax).trans operatorWord) ((congrFun control.registers .si).trans argumentWord)
    kind dispatchFrame.code dispatchIp
  obtain ⟨headerOut,headerTrace,tailTrace⟩ := apply_cdr_split (n := 4) (m := 11) remainderTrace
  have same := header.2.2 headerOut headerTrace
  subst headerOut
  have upperTail : ((builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .sp).toNat+1 < 32768 := by
    rw [header.2.1.frame.stack,dispatchFrame.stack]
    exact upper
  have tail := cdr_builtin_tail_actual_post header.2.1.representation firstCell
    header.2.1.argumentWord header.2.1.operatorWord kind
    (header.2.1.frame.direction.trans (dispatchFrame.direction.trans forward))
    header.2.1.code header.2.1.entry upperTail tailTrace
  have upperMiddle : ((applyDispatch dispatchAuxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [dispatchFrame.stack]
    exact upper
  exact apply_tail_apply_post_compose dispatchFrame
    (apply_tail_apply_post_compose header.2.1.frame tail upperMiddle) upper

/-- The exact assembly CDR rule matches the whole actual Apply path for all
of its low-symbol interval, including both represented reads and real SCASW.
Remaining builtin cases and mutual evaluator induction stay separate obligations. -/
theorem apply_cdr_refinement {effects : AssemblyLisp.PrimitiveEffects} {semantic : AssemblyLisp.EvalState}
    {st : State} {symbol : Nat} {arguments first rest value other environment : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic first = some (other,value))
    (operatorWord : st.regs .ax = encodePtr (.atom symbol)) (argumentWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .cdr) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (upper : (st.regs .sp).toNat+1 < 32768)
    (dispatchAuxiliary : Bool) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic value [] ∧
    ArchitectureCore.Steps 17 st (applyCdrRun dispatchAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (applyCdrRun dispatchAuxiliary st) value :=
  ⟨.cdr kind cell firstCell,apply_cdr_execution rep cell firstCell operatorWord argumentWord kind forward code entry upper dispatchAuxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_cdr_execution
#print axioms SectorLisp.X86.apply_cdr_actual_post
#print axioms SectorLisp.X86.apply_cdr_refinement
