import SectorLisp.X86.AssocRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive EvalAtomSite where
  | test | nilBranch | symbolBranch | ret
  deriving DecidableEq, Repr

def evalAtomSiteOffset : EvalAtomSite → Nat
  | .test => 409 | .nilBranch => 411 | .symbolBranch => 413 | .ret => 468

def evalAtomSiteLength : EvalAtomSite → Nat
  | .ret => 1
  | _ => 2

def evalAtomSiteInstruction : EvalAtomSite → RuntimeCore.Instruction
  | .test => .base (.testWord .ax .ax)
  | .nilBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 55))))
  | .symbolBranch => .base (.base (.core (.branch .notSign (BitVec.ofNat 16 65495))))
  | .ret => .base (.base (.core .ret))

theorem eval_atom_site_certificate (site : EvalAtomSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (evalAtomSiteLength site)).map
      (fun i => binaryByte (evalAtomSiteOffset site+i)) ++ suffix) =
      some (evalAtomSiteInstruction site,evalAtomSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem eval_atom_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalAtomSite)
    (entry : st.ip = BitVec.ofNat 16 (evalAtomSiteOffset site)) :
    ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (evalAtomSiteInstruction site) (evalAtomSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (evalAtomSiteOffset site) (evalAtomSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact eval_atom_site_certificate site

theorem eval_atom_site_decoded {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalAtomSite)
    (entry : st.ip = BitVec.ofNat 16 (evalAtomSiteOffset site)) :
    RuntimeCore.decode (fetch st) = some (evalAtomSiteInstruction site,evalAtomSiteLength site) := by
  have consumed := fetch_runtime_prefix loaded (evalAtomSiteOffset site) (evalAtomSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := eval_atom_site_certificate site ((fetch st).drop (evalAtomSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  exact window

/-- Every actual extended-model step at these bytes chooses the AF parameter
of the real instruction action. Thus the later proof cannot silently select
a convenient TEST auxiliary flag. -/
theorem eval_atom_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : EvalAtomSite)
    (entry : st.ip = BitVec.ofNat 16 (evalAtomSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary
      (evalAtomSiteInstruction site) (evalAtomSiteLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict
    (eval_atom_site_decoded loaded site entry) actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (eval_atom_site_step loaded site entry auxiliary))⟩

theorem eval_atom_site_architecture_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : EvalAtomSite) (entry : st.ip = BitVec.ofNat 16 (evalAtomSiteOffset site)) (auxiliary : Bool) :
    ArchitectureCore.Step st (RuntimeCore.execute auxiliary
      (evalAtomSiteInstruction site) (evalAtomSiteLength site) st) :=
  ArchitectureCore.base_step_lift ⟨auxiliary,eval_atom_site_step loaded site entry auxiliary⟩

/-- The branch/RET instructions retain the incoming flag state and ignore
the AF choice. TEST is the only nondeterministic action in this prefix. -/
theorem eval_atom_base_action (site : EvalAtomSite) (apart : site ≠ .test)
    (st : State) (auxiliary : Bool) :
    RuntimeCore.execute auxiliary (evalAtomSiteInstruction site) (evalAtomSiteLength site) st =
      RuntimeCore.execute false (evalAtomSiteInstruction site) (evalAtomSiteLength site) st := by
  cases site <;> simp_all [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute]

def evalAtomTest (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (evalAtomSiteInstruction .test) 2 st

def evalAtomZero (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (evalAtomSiteInstruction .nilBranch) 2 (evalAtomTest auxiliary st)

def evalAtomSymbol (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (evalAtomSiteInstruction .symbolBranch) 2 (evalAtomZero auxiliary st)

def evalAtomRet (st : State) := RuntimeCore.execute false (evalAtomSiteInstruction .ret) 1 st
def evalAtomNil (auxiliary : Bool) (st : State) := evalAtomRet (evalAtomZero auxiliary st)

structure EvalReadOnly (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  registers : after.regs = before.regs
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

private theorem eval_frame_trans {before middle after : State}
    (first : EvalReadOnly before middle) (second : EvalReadOnly middle after) :
    EvalReadOnly before after :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    second.registers.trans first.registers,second.direction.trans first.direction,
    second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

theorem eval_atom_test_frame (auxiliary : Bool) (st : State) :
    EvalReadOnly st (evalAtomTest auxiliary st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem eval_branch_frame (st : State) (condition : Condition) (displacement : Word) :
    EvalReadOnly st (RuntimeCore.execute false (.base (.base (.core (.branch condition displacement)))) 2 st) := by
  simp only [RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem eval_atom_zero_frame (auxiliary : Bool) (st : State) :
    EvalReadOnly st (evalAtomZero auxiliary st) :=
  eval_frame_trans (eval_atom_test_frame auxiliary st)
    (eval_branch_frame (evalAtomTest auxiliary st) .equal (BitVec.ofNat 16 55))

theorem eval_atom_symbol_frame (auxiliary : Bool) (st : State) :
    EvalReadOnly st (evalAtomSymbol auxiliary st) :=
  eval_frame_trans (eval_atom_zero_frame auxiliary st)
    (eval_branch_frame (evalAtomZero auxiliary st) .notSign (BitVec.ofNat 16 65495))

private theorem word_test_self (word : Word) : word &&& word = word := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- ZF and SF are the defined TEST flags for all AF choices. Only bounded
encoding, not a logical branch premise, converts these tests into Lisp cases. -/
theorem eval_atom_test_flags (auxiliary : Bool) (st : State) :
    ((evalAtomTest auxiliary st).flags.zero = true ↔ st.regs .ax = 0) ∧
    ((evalAtomTest auxiliary st).flags.sign = false ↔ (st.regs .ax).toNat < 32768) := by
  constructor
  · change (((st.regs .ax &&& st.regs .ax) == 0) = true) ↔ _
    rw [word_test_self]
    exact beq_iff_eq
  · change decide (32768 ≤ (st.regs .ax &&& st.regs .ax).toNat) = false ↔ _
    rw [word_test_self]
    by_cases high : 32768 ≤ (st.regs .ax).toNat
    · simp [high] <;> omega
    · simp [high] <;> omega

theorem eval_atom_test_ip {st : State} (auxiliary : Bool) (entry : st.ip = 409) :
    (evalAtomTest auxiliary st).ip = BitVec.ofNat 16 411 := by
  simp [evalAtomTest,evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]

theorem eval_atom_zero_ip {st : State} (auxiliary : Bool) (entry : st.ip = 409) :
    (evalAtomZero auxiliary st).ip =
      if (evalAtomTest auxiliary st).flags.zero then BitVec.ofNat 16 468 else BitVec.ofNat 16 413 := by
  unfold evalAtomZero
  simp only [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds]
  rw [eval_atom_test_ip auxiliary entry]
  by_cases zero : (evalAtomTest auxiliary st).flags.zero = true <;> simp_all [setIp]

theorem eval_atom_symbol_ip {st : State} (auxiliary : Bool) (entry : st.ip = 409)
    (nonzero : (evalAtomTest auxiliary st).flags.zero = false)
    (atom : (evalAtomTest auxiliary st).flags.sign = false) :
    (evalAtomSymbol auxiliary st).ip = BitVec.ofNat 16 374 := by
  have zeroIp : (evalAtomZero auxiliary st).ip = BitVec.ofNat 16 413 := by
    rw [eval_atom_zero_ip auxiliary entry,nonzero]
    rfl
  have sign : (evalAtomZero auxiliary st).flags.sign = false := by
    unfold evalAtomZero
    simp only [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,nonzero]
    exact atom
  unfold evalAtomSymbol
  simp only [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,sign]
  rw [zeroIp]
  simp [setIp]

theorem eval_readonly_memory {semantic : AssemblyLisp.EvalState} {before after : State}
    (rep : EvalMemoryRep semantic before) (frame : EvalReadOnly before after) : EvalMemoryRep semantic after := by
  refine ⟨?_,?_,(congrFun frame.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun frame.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr cell
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr cell
  · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun frame.segments .ds)
    · intro symbol car cdr defined distance field
      rw [frame.memory]
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1

theorem eval_readonly_assoc_frame {before after : State} (frame : EvalReadOnly before after) :
    AssocLoopFrame before after :=
  ⟨frame.memory,frame.segments,(fun reg _ _ => congrFun frame.registers reg),
    frame.direction,frame.interrupt,frame.trap⟩

private theorem eval_readonly_code {before after : State} (loaded : RuntimeCodeLoaded before)
    (frame : EvalReadOnly before after) : RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

/-- NIL uses the real TEST, JZ and single consumed RET byte. The first step
admits either AF value; every branch is obtained from the actual AX word. -/
theorem eval_atom_nil_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0) (auxiliary : Bool) :
    ArchitectureCore.Steps 3 st (evalAtomNil auxiliary st) := by
  have testCode := eval_readonly_code loaded (eval_atom_test_frame auxiliary st)
  have testIp := eval_atom_test_ip auxiliary entry
  have zero : (evalAtomTest auxiliary st).flags.zero = true :=
    (eval_atom_test_flags auxiliary st).1.mpr nil
  have retCode := eval_readonly_code loaded (eval_atom_zero_frame auxiliary st)
  have retIp : (evalAtomZero auxiliary st).ip = 468 := by
    rw [eval_atom_zero_ip auxiliary entry,zero]
    rfl
  exact .succ (eval_atom_site_architecture_step loaded .test entry auxiliary)
    (.succ (eval_atom_site_architecture_step testCode .nilBranch testIp false)
      (.succ (eval_atom_site_architecture_step retCode .ret retIp false) (.zero _)))

/-- Classification of every real NIL execution, not just one chosen trace.
Its output may retain either TEST AF value; all other actions are the same
real JZ/RET data actions, consuming only their fixed instruction prefixes. -/
theorem eval_atom_nil_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (actual : ArchitectureCore.Steps 3 st out) :
    ∃ auxiliary, out = evalAtomNil auxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := eval_atom_site_cases loaded .test entry first
    cases firstEqual
    have testCode := eval_readonly_code loaded (eval_atom_test_frame auxiliary st)
    have testIp := eval_atom_test_ip auxiliary entry
    cases tail with
    | succ second tail =>
      obtain ⟨secondAuxiliary,secondEqual⟩ :=
        eval_atom_site_cases testCode .nilBranch testIp second
      have equalSecond : _ = evalAtomZero auxiliary st :=
        secondEqual.trans (eval_atom_base_action .nilBranch (by decide)
          (evalAtomTest auxiliary st) secondAuxiliary)
      cases equalSecond
      have zero : (evalAtomTest auxiliary st).flags.zero = true :=
        (eval_atom_test_flags auxiliary st).1.mpr nil
      have retIp : (evalAtomZero auxiliary st).ip = 468 := by
        rw [eval_atom_zero_ip auxiliary entry,zero]
        rfl
      have retCode := eval_readonly_code loaded (eval_atom_zero_frame auxiliary st)
      cases tail with
      | succ third final =>
        obtain ⟨thirdAuxiliary,thirdEqual⟩ := eval_atom_site_cases retCode .ret retIp third
        cases final
        exact ⟨auxiliary,thirdEqual.trans (eval_atom_base_action .ret (by decide)
          (evalAtomZero auxiliary st) thirdAuxiliary)⟩

/-- A nonzero atom's real TEST/JZ/JNS prefix reaches Assoc at 374. The AX
bound supplies SF=0; no chosen AF or desired lookup result selects the branch. -/
theorem eval_atom_symbol_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nonzero : st.regs .ax ≠ 0) (atom : (st.regs .ax).toNat < 32768)
    (auxiliary : Bool) : ArchitectureCore.Steps 3 st (evalAtomSymbol auxiliary st) ∧
      (evalAtomSymbol auxiliary st).ip = BitVec.ofNat 16 374 := by
  have testCode := eval_readonly_code loaded (eval_atom_test_frame auxiliary st)
  have testIp := eval_atom_test_ip auxiliary entry
  have zero : (evalAtomTest auxiliary st).flags.zero = false := by
    cases flag : (evalAtomTest auxiliary st).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((eval_atom_test_flags auxiliary st).1.mp flag))
  have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
    rw [eval_atom_zero_ip auxiliary entry,zero]
    rfl
  have secondCode := eval_readonly_code loaded (eval_atom_zero_frame auxiliary st)
  have sign := (eval_atom_test_flags auxiliary st).2.mpr atom
  exact ⟨.succ (eval_atom_site_architecture_step loaded .test entry auxiliary)
    (.succ (eval_atom_site_architecture_step testCode .nilBranch testIp false)
      (.succ (eval_atom_site_architecture_step secondCode .symbolBranch secondIp false) (.zero _))),
    eval_atom_symbol_ip auxiliary entry zero sign⟩

/-- Every observed three-step nonzero-atom prefix is one of the actual AF
variants and reaches Assoc. The bound is an input-word bound; the destination
is derived from real TEST/JZ/JNS rather than assumed by a caller contract. -/
theorem eval_atom_symbol_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nonzero : st.regs .ax ≠ 0) (atom : (st.regs .ax).toNat < 32768)
    (actual : ArchitectureCore.Steps 3 st out) :
    ∃ auxiliary, out = evalAtomSymbol auxiliary st ∧ out.ip = BitVec.ofNat 16 374 := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := eval_atom_site_cases loaded .test entry first
    cases firstEqual
    have testCode := eval_readonly_code loaded (eval_atom_test_frame auxiliary st)
    have testIp := eval_atom_test_ip auxiliary entry
    cases tail with
    | succ second tail =>
      obtain ⟨secondAuxiliary,secondEqual⟩ := eval_atom_site_cases testCode .nilBranch testIp second
      have equalSecond : _ = evalAtomZero auxiliary st :=
        secondEqual.trans (eval_atom_base_action .nilBranch (by decide)
          (evalAtomTest auxiliary st) secondAuxiliary)
      cases equalSecond
      have zero : (evalAtomTest auxiliary st).flags.zero = false := by
        cases flag : (evalAtomTest auxiliary st).flags.zero with
        | false => rfl
        | true => exact False.elim (nonzero ((eval_atom_test_flags auxiliary st).1.mp flag))
      have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
        rw [eval_atom_zero_ip auxiliary entry,zero]
        rfl
      have secondCode := eval_readonly_code loaded (eval_atom_zero_frame auxiliary st)
      cases tail with
      | succ third final =>
        obtain ⟨thirdAuxiliary,thirdEqual⟩ :=
          eval_atom_site_cases secondCode .symbolBranch secondIp third
        cases final
        have same : _ = evalAtomSymbol auxiliary st :=
          thirdEqual.trans (eval_atom_base_action .symbolBranch (by decide)
            (evalAtomZero auxiliary st) thirdAuxiliary)
        refine ⟨auxiliary,same,?_⟩
        rw [same]
        exact eval_atom_symbol_ip auxiliary entry zero ((eval_atom_test_flags auxiliary st).2.mpr atom)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_atom_site_certificate
#print axioms SectorLisp.X86.eval_atom_site_step
#print axioms SectorLisp.X86.eval_atom_site_decoded
#print axioms SectorLisp.X86.eval_atom_site_cases
#print axioms SectorLisp.X86.eval_atom_site_architecture_step
#print axioms SectorLisp.X86.eval_atom_base_action
#print axioms SectorLisp.X86.eval_atom_test_frame
#print axioms SectorLisp.X86.eval_atom_zero_frame
#print axioms SectorLisp.X86.eval_atom_symbol_frame
#print axioms SectorLisp.X86.eval_atom_test_flags
#print axioms SectorLisp.X86.eval_atom_test_ip
#print axioms SectorLisp.X86.eval_atom_zero_ip
#print axioms SectorLisp.X86.eval_atom_symbol_ip
#print axioms SectorLisp.X86.eval_readonly_memory
#print axioms SectorLisp.X86.eval_readonly_assoc_frame
#print axioms SectorLisp.X86.eval_atom_nil_steps
#print axioms SectorLisp.X86.eval_atom_nil_actual
#print axioms SectorLisp.X86.eval_atom_symbol_steps
#print axioms SectorLisp.X86.eval_atom_symbol_actual
