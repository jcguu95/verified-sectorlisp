import SectorLisp.X86.BuiltinControlFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem resolve_dispatch_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem resolve_dispatch_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

private theorem resolve_compare_frame (st : State) (left right target : Word) :
    PairlisControlFrame st (setIp (setFlags st (aluFlags .cmp left right st.flags)) target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem resolve_branch_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    PairlisControlFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- CMP AX,50 followed by the taken JA preserves all register words and all
memory. The true noncanonical unsigned interval remains symbol >50. -/
theorem resolve_builtin_control_frame (st : State) : PairlisControlFrame st (builtinHeader2 st) := by
  have first : PairlisControlFrame st (builtinHeader1 st) := resolve_compare_frame st _ _ _
  have second : PairlisControlFrame (builtinHeader1 st) (builtinHeader2 st) := resolve_branch_frame _ _ _ _
  exact builtin_control_frame_trans first second

/-- The actual taken branch target329 follows from the represented bounded
symbol and CMP-defined CF/ZF; AF is never a supplied branch result. -/
theorem resolve_builtin_dispatch_ips {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (above : 50 < symbol)
    (bounded : symbol < 32768) (entry : st.ip = 251) :
    (builtinHeader1 st).ip = 254 ∧ (builtinHeader2 st).ip = 329 := by
  have fullBound : symbol < 65536 := by omega
  have carry : (builtinHeader1 st).flags.carry = false := by
    change decide ((st.regs .ax).toNat < (BitVec.ofNat 16 50).toNat) = false
    rw [word]
    simp only [encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fullBound]
    simp [show ¬symbol<50 from by omega]
  have different : st.regs .ax ≠ BitVec.ofNat 16 50 := by
    intro same
    have number := congrArg BitVec.toNat same
    rw [word] at number
    simp only [encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fullBound] at number
    omega
  have zero : (builtinHeader1 st).flags.zero = false := eval_subtract_beq_zero_false different
  have takeBranch : conditionHolds (builtinHeader1 st).flags .above = true := by
    simp only [conditionHolds,carry,zero]
    rfl
  have first : (builtinHeader1 st).ip = 254 := by
    simp [builtinHeader1,builtinSiteInstruction,RuntimeCore.execute,setIp,entry]
  refine ⟨first,?_⟩
  unfold builtinHeader2
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,takeBranch]
  rw [first]
  simp [setIp,signedByte]

/-- Every actual two-step high-symbol builtin prefix consumes CMP251 and
JA254 and reaches .resolv329. No argument cell is fetched on this branch. -/
theorem resolve_builtin_dispatch_execution {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (above : 50 < symbol)
    (bounded : symbol < 32768) (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 2 st (builtinHeader2 st) ∧ (builtinHeader2 st).ip = 329 ∧
    RuntimeCodeLoaded (builtinHeader2 st) ∧
    (∀ actual, ArchitectureCore.Steps 2 st actual → actual = builtinHeader2 st) := by
  have ips := resolve_builtin_dispatch_ips word above bounded entry
  have memory : PairlisControlFrame st (builtinHeader1 st) := resolve_compare_frame st _ _ _
  have code1 : RuntimeCodeLoaded (builtinHeader1 st) := by
    intro i inside
    simpa [memory.memory,memory.segments] using code i inside
  have frame := resolve_builtin_control_frame st
  have finalCode : RuntimeCodeLoaded (builtinHeader2 st) := by
    intro i inside
    simpa [frame.memory,frame.segments] using code i inside
  have first : ArchitectureCore.Step st (builtinHeader1 st) :=
    ArchitectureCore.base_step_lift ⟨false,builtin_site_step code .limit entry false⟩
  have second : ArchitectureCore.Step (builtinHeader1 st) (builtinHeader2 st) :=
    ArchitectureCore.base_step_lift ⟨false,builtin_site_step code1 .resolve ips.1 false⟩
  refine ⟨.succ first (.succ second (.zero _)),ips.2,finalCode,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    obtain ⟨auxiliary,same⟩ := builtin_site_cases code .limit entry first
    have fixed := builtin_site_action_fixed .limit auxiliary st (by decide) (by decide) (by decide)
    have equality : _ = builtinHeader1 st := same.trans fixed
    cases equality
    cases tail with
    | succ second final =>
      obtain ⟨auxiliary,same⟩ := builtin_site_cases code1 .resolve ips.1 second
      cases final
      exact same.trans (builtin_site_action_fixed .resolve auxiliary _ (by decide) (by decide) (by decide))

structure ResolveDispatchPost (semantic : AssemblyLisp.EvalState) (before out : State) : Prop where
  frame : ApplyTailFrame semantic semantic before out
  control : PairlisControlFrame before out
  entry : out.ip = 329

/-- Actual Apply334 TEST/JNS followed by CMP/JA reaches .resolv329 in four
instructions for every admitted TEST AF, preserving the entire caller frame. -/
theorem resolve_dispatch_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    (rep : EvalMemoryRep semantic st) (word : st.regs .ax = encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol = .resolve) (bounded : symbol < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) :
    ∃ out : State, ArchitectureCore.Steps 4 st out ∧ ResolveDispatchPost semantic st out ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual → ResolveDispatchPost semantic st actual) := by
  have above := (AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind
  have remaining : ∀ auxiliary : Bool,
      ArchitectureCore.Steps 2 (applyDispatch auxiliary st) (builtinHeader2 (applyDispatch auxiliary st)) ∧
      ResolveDispatchPost semantic st (builtinHeader2 (applyDispatch auxiliary st)) ∧
      (∀ actual, ArchitectureCore.Steps 2 (applyDispatch auxiliary st) actual →
        actual = builtinHeader2 (applyDispatch auxiliary st)) := by
    intro auxiliary
    have dispatch := apply_dispatch_tail_frame rep code auxiliary
    have control := apply_dispatch_frame auxiliary st
    have prefixRun := resolve_builtin_dispatch_execution ((congrFun control.registers .ax).trans word)
      above bounded dispatch.code (apply_atom_dispatch_ip word bounded entry auxiliary)
    have fullFrame := builtin_control_frame_trans control (resolve_builtin_control_frame _)
    exact ⟨prefixRun.1,⟨builtin_control_apply_tail_frame rep code fullFrame,fullFrame,prefixRun.2.1⟩,prefixRun.2.2.2⟩
  have chosen := remaining false
  refine ⟨builtinHeader2 (applyDispatch false st),resolve_dispatch_append (apply_dispatch_steps code entry false) chosen.1,
    chosen.2.1,?_⟩
  intro actual observed
  obtain ⟨middle,prefixRun,suffixRun⟩ := resolve_dispatch_split (n := 2) (m := 2) observed
  obtain ⟨auxiliary,same⟩ := apply_dispatch_actual code entry prefixRun
  subst middle
  have tailRun := remaining auxiliary
  rw [tailRun.2.2 actual suffixRun]
  exact tailRun.2.1

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_builtin_control_frame
#print axioms SectorLisp.X86.resolve_builtin_dispatch_ips
#print axioms SectorLisp.X86.resolve_builtin_dispatch_execution
#print axioms SectorLisp.X86.resolve_dispatch_execution
