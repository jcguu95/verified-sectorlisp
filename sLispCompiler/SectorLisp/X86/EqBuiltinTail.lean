import SectorLisp.X86.BinaryBuiltinEntry
import SectorLisp.X86.EqTailRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem eq_builtin_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem eq_builtin_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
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

private theorem eq_builtin_not_cons {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol = .eq) : symbol ≠ 42 := by
  intro equal
  subst symbol
  simp [AssemblyLisp.builtinKind] at kind

def eqBuiltinTailRun (firstAuxiliary lastAuxiliary : Bool) (st : State) := eqTail4 firstAuxiliary lastAuxiliary (binaryBuiltinEntryRun st)

/-- The actual EQ builtin tail: comparison/argument11 then XOR/JNE/result/RET4.
Its real operands and entire EQ dispatch interval are derived before the XOR. -/
theorem eq_builtin_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .eq)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (pWord : st.regs .di = encodePtr p) (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 260)
    (upper : (st.regs .sp).toNat+1 <32768) (firstAuxiliary lastAuxiliary : Bool) :
    ArchitectureCore.Steps 15 st (eqBuiltinTailRun firstAuxiliary lastAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (eqBuiltinTailRun firstAuxiliary lastAuxiliary st) (AssemblyLisp.eqResult p q) := by
  obtain ⟨lower,range⟩ := builtin_binary_kind_bounds (Or.inl kind)
  have prefixTrace := binary_builtin_entry_execution rep first second word lower range argumentsWord pWord bx code entry
  have notCons := eq_builtin_not_cons kind
  have tailEntry : (binaryBuiltinEntryRun st).ip = 281 := by simpa [notCons] using prefixTrace.2.entry
  have suffix := eq_tail_execution prefixTrace.2.representation prefixTrace.2.firstBound prefixTrace.2.secondBound
    prefixTrace.2.firstWord prefixTrace.2.secondWord prefixTrace.2.code tailEntry firstAuxiliary lastAuxiliary
  exact ⟨eq_builtin_append prefixTrace.1 suffix.1,apply_tail_apply_post_compose prefixTrace.2.frame suffix.2 upper⟩

/-- All observed complete fifteen-step EQ builtin tails meet the same semantic
word-identity result and real caller post, independently of XOR AF choices. -/
theorem eq_builtin_tail_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .eq)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (pWord : st.regs .di = encodePtr p) (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 260)
    (upper : (st.regs .sp).toNat+1 <32768) (actual : ArchitectureCore.Steps 15 st out) :
    ApplyProcedurePost semantic semantic st out (AssemblyLisp.eqResult p q) := by
  obtain ⟨lower,range⟩ := builtin_binary_kind_bounds (Or.inl kind)
  obtain ⟨middle,prefixTrace,suffixTrace⟩ := eq_builtin_split (n := 11) (m := 4) actual
  have post := binary_builtin_entry_actual_post rep first second word lower range argumentsWord pWord bx code entry prefixTrace
  have notCons := eq_builtin_not_cons kind
  have tailEntry : middle.ip = 281 := by simpa [notCons] using post.entry
  have suffix := eq_tail_actual_post post.representation post.firstBound post.secondBound post.firstWord post.secondWord post.code tailEntry suffixTrace
  exact apply_tail_apply_post_compose post.frame suffix upper

end SectorLisp.X86

#print axioms SectorLisp.X86.eq_builtin_tail_execution
#print axioms SectorLisp.X86.eq_builtin_tail_actual_post
