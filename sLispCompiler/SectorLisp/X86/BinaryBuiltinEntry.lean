import SectorLisp.X86.BinaryArguments

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem binary_entry_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem binary_entry_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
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

def binaryBuiltinEntryRun (st : State) := binaryArgs3 (cdrBranch8 st)

structure BinaryBuiltinEntryPost (semantic : AssemblyLisp.EvalState) (before out : State) (symbol : Nat) (p q : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = (if symbol=42 then 240 else 281)
  firstWord : out.regs .di = encodePtr p
  firstBound : PtrInHeap semantic.data.next p
  secondWord : out.regs .ax = encodePtr q
  secondBound : PtrInHeap semantic.data.next q
  frame : ApplyTailFrame semantic semantic before out

private theorem binary_builtin_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {p q : Ptr}
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (argsPost : BinaryArgumentEntryPost semantic (cdrBranch8 st) out p q) : BinaryBuiltinEntryPost semantic st out symbol p q := by
  have branch := binary_builtin_frame st
  have memory : out.memory = st.memory := argsPost.frame.memory.trans branch.memory
  have segments : out.segments = st.segments := argsPost.frame.segments.trans branch.segments
  refine ⟨argsPost.representation,argsPost.code,?_,argsPost.firstWord,argsPost.firstBound,argsPost.secondWord,argsPost.secondBound,?_⟩
  · rw [argsPost.entry,binary_builtin_zero word lower upper]
    by_cases equal : symbol=42 <;> simp [equal]
  · refine ⟨argsPost.representation,argsPost.code,
      (argsPost.frame.registers .sp (by decide) (by decide)).trans (congrFun branch.registers .sp),
      (argsPost.frame.registers .bx (by decide) (by decide)).trans (congrFun branch.registers .bx),segments,
      (congrArg (fun flags => flags.direction) argsPost.frame.flags).trans branch.direction,
      (congrArg (fun flags => flags.interrupt) argsPost.frame.flags).trans branch.interrupt,
      (congrArg (fun flags => flags.trap) argsPost.frame.flags).trans branch.trap,?_,Nat.le_refl _,?_⟩
    · intro offset above bounded
      unfold loadWord
      rw [memory,segments]
    · intro address old
      rfl

/-- Eleven actual comparison/argument instructions derive both typed operands,
the real CONS/EQ entry and the original caller frame; no callee result assumed. -/
theorem binary_builtin_entry_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest))
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (argumentsWord : st.regs .si = encodePtr arguments) (pWord : st.regs .di = encodePtr p)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    ArchitectureCore.Steps 11 st (binaryBuiltinEntryRun st) ∧ BinaryBuiltinEntryPost semantic st (binaryBuiltinEntryRun st) symbol p q := by
  have branchFrame := binary_builtin_frame st
  have frame := builtin_control_apply_tail_frame rep code branchFrame
  have branch := binary_builtin_steps word lower upper code entry
  have argumentEntry := (binary_builtin_ips word lower upper entry).2.2.2.2.2.2.2
  have args := binary_arguments_execution frame.representation first second
    ((congrFun branchFrame.registers .si).trans argumentsWord) ((congrFun branchFrame.registers .di).trans pWord)
    ((congrFun branchFrame.registers .bx).trans bx) frame.code argumentEntry
  exact ⟨binary_entry_append branch.1 args.1,binary_builtin_post word lower upper args.2.1⟩

/-- Every observed eleven-step prefix reaches the same represented operands
and actual branch target with its original caller return slot intact. -/
theorem binary_builtin_entry_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest))
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (argumentsWord : st.regs .si = encodePtr arguments) (pWord : st.regs .di = encodePtr p)
    (bx : st.regs .bx = 2) (code : RuntimeCodeLoaded st) (entry : st.ip = 260) (actual : ArchitectureCore.Steps 11 st out) :
    BinaryBuiltinEntryPost semantic st out symbol p q := by
  obtain ⟨middle,branchTrace,argsTrace⟩ := binary_entry_split (n := 8) (m := 3) actual
  have branch := binary_builtin_steps word lower upper code entry
  have same := branch.2 middle branchTrace
  subst middle
  have branchFrame := binary_builtin_frame st
  have frame := builtin_control_apply_tail_frame rep code branchFrame
  have argumentEntry := (binary_builtin_ips word lower upper entry).2.2.2.2.2.2.2
  have args := binary_arguments_execution frame.representation first second
    ((congrFun branchFrame.registers .si).trans argumentsWord) ((congrFun branchFrame.registers .di).trans pWord)
    ((congrFun branchFrame.registers .bx).trans bx) frame.code argumentEntry
  exact binary_builtin_post word lower upper (args.2.2 out argsTrace)

end SectorLisp.X86

#print axioms SectorLisp.X86.binary_builtin_entry_execution
#print axioms SectorLisp.X86.binary_builtin_entry_actual_post
