import SectorLisp.X86.FixedRuntimeSites
import SectorLisp.X86.InterruptData

namespace SectorLisp.X86.ArchitectureCore

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Software instruction transitions without intervening asynchronous events.
INT enters the vector handler; BIOS execution is a separate environment
relation and is never collapsed into a desired interpreter result. -/
inductive Instruction where
  | base : RuntimeCore.Instruction → Instruction
  | interrupt : Byte → Instruction
  | iret : Instruction
  deriving DecidableEq, Repr

def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match RuntimeCore.decode bytes with
  | some (instruction,length) => some (.base instruction,length)
  | none => match bytes with
    | 0xcd :: vector :: _ => some (.interrupt (BitVec.ofNat 8 vector),2)
    | 0xcf :: _ => some (.iret,1)
    | _ => none

inductive Action : Instruction → Nat → State → State → Prop where
  | base (auxiliary : Bool) (instruction : RuntimeCore.Instruction) (length : Nat) (st : State) :
      Action (.base instruction) length st (RuntimeCore.execute auxiliary instruction length st)
  | interrupt (vector : Byte) (length : Nat) (st : State) (image : Word)
      (valid : FlagsImage st.flags image) :
      Action (.interrupt vector) length st (interruptData st vector length image)
  | iret (length : Nat) (st : State) : Action .iret length st (iretData st)

def Step (st out : State) : Prop :=
  ∃ instruction length, decode (fetch st) = some (instruction,length) ∧
    Action instruction length st out

inductive Steps : Nat → State → State → Prop where
  | zero (st) : Steps 0 st st
  | succ {n st next out} : Step st next → Steps n next out → Steps (n+1) st out

theorem base_decode {bytes : List Nat} {instruction : RuntimeCore.Instruction} {length : Nat}
    (old : RuntimeCore.decode bytes = some (instruction,length)) :
    decode bytes = some (.base instruction,length) := by
  simp only [decode,old]

theorem base_step_lift {st out : State} (old : RuntimeCore.Step st out) : Step st out := by
  obtain ⟨auxiliary,old⟩ := old
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at old
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    have output : RuntimeCore.execute auxiliary instruction length st = out := by
      simpa [RuntimeCore.stepWithAuxiliary,decoded] using old
    rw [← output]
    exact ⟨.base instruction,length,base_decode decoded,.base auxiliary instruction length st⟩

theorem base_steps_lift {count : Nat} {st out : State}
    (old : RuntimeCore.Steps count st out) : Steps count st out := by
  induction old with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ (base_step_lift instruction) ih

theorem core_steps_lift {count : Nat} {st out : State}
    (old : SectorLisp.X86.Steps count st out) : Steps count st out :=
  base_steps_lift (RuntimeCore.core_steps_lift old)

/-- If the original decoder recognizes the current bytes, every extended
transition is an original RuntimeCore transition. In particular, INT/IRET
cannot introduce an alternative interpretation of an existing GC opcode. -/
theorem base_step_restrict {st out : State} {instruction : RuntimeCore.Instruction}
    {length : Nat} (recognized : RuntimeCore.decode (fetch st) = some (instruction,length))
    (actual : Step st out) : RuntimeCore.Step st out := by
  obtain ⟨actualInstruction,actualLength,decoded,action⟩ := actual
  have same : (Instruction.base instruction,length) = (actualInstruction,actualLength) :=
    Option.some.inj ((base_decode recognized).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases action with
  | base auxiliary =>
    exact ⟨auxiliary,by simp [RuntimeCore.stepWithAuxiliary,recognized]⟩

/-- The existing Core instruction has the same output under every transition
of the extended model, including all admitted undefined AF choices. -/
theorem core_step_exact {st expected out : State}
    (old : SectorLisp.X86.step st = some expected) (actual : Step st out) : out = expected := by
  have original := RuntimeCore.core_step_all_choices old false
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at original
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    exact RuntimeCore.core_step_exact old (base_step_restrict decoded actual)

/-- A complete previously proved GC trace is exact, not merely possible,
under the larger instruction relation. The statement applies at its original
step count; environment interventions remain separate obligations. -/
theorem core_trace_exact {count : Nat} {st expected : State}
    (old : SectorLisp.X86.Steps count st expected) :
    ∀ {out}, Steps count st out → out = expected := by
  induction old with
  | zero st =>
    intro out actual
    cases actual
    rfl
  | succ instruction tail ih =>
    intro out actual
    cases actual with
    | succ actualInstruction actualTail =>
      have same := core_step_exact instruction actualInstruction
      cases same
      exact ih actualTail

/-- The conservative extension also retains string instructions exactly.
The rule covers SCASW/LODSW used by the evaluator, for every admitted AF
choice of the enclosing logic model. -/
theorem full_step_all_choices {st out : State} (old : FullCore.step st = some out) :
    ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st = some out := by
  intro auxiliary
  exact RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices old auxiliary)

theorem full_step_exact {st expected out : State}
    (old : FullCore.step st = some expected) (actual : Step st out) : out = expected := by
  have original := full_step_all_choices old false
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at original
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    obtain ⟨auxiliary,transition⟩ := base_step_restrict decoded actual
    exact Option.some.inj (transition.symm.trans (full_step_all_choices old auxiliary))

theorem full_trace_exact {count : Nat} {st expected : State}
    (old : FullCore.Steps count st expected) :
    ∀ {out}, Steps count st out → out = expected := by
  induction old with
  | zero st =>
    intro out actual
    cases actual
    rfl
  | succ instruction tail ih =>
    intro out actual
    cases actual with
    | succ actualInstruction actualTail =>
      have same := full_step_exact instruction actualInstruction
      cases same
      exact ih actualTail

theorem runtime_decode_window {st : State} (loaded : RuntimeCodeLoaded st)
    (offset count : Nat) (entry : st.ip = BitVec.ofNat 16 offset)
    (countBound : count ≤ 6) (codeBound : offset+count ≤ 471)
    {instruction : Instruction} {length : Nat}
    (decoded : ∀ suffix : List Nat,
      decode ((List.range count).map (fun i => binaryByte (offset+i)) ++ suffix) =
        some (instruction,length)) :
    decode (fetch st) = some (instruction,length) := by
  have consumed := fetch_runtime_prefix loaded offset count entry countBound codeBound
  have window := decoded ((fetch st).drop count)
  rw [← consumed,List.take_append_drop] at window
  exact window

inductive InterruptSite where
  | keyboard | teletype
  deriving DecidableEq, Repr

def interruptSiteOffset : InterruptSite → Nat
  | .keyboard => 98
  | .teletype => 151

def interruptSiteVector : InterruptSite → Byte
  | .keyboard => BitVec.ofNat 8 0x16
  | .teletype => BitVec.ofNat 8 0x10

/-- The two INT prefixes are checked against the pinned image, with arbitrary
following fetch bytes. This proves decode and length, not BIOS correctness. -/
theorem fixed_interrupt_certificate (site : InterruptSite) (suffix : List Nat) :
    decode ((List.range 2).map (fun i => binaryByte (interruptSiteOffset site+i)) ++ suffix) =
      some (.interrupt (interruptSiteVector site),2) := by
  cases site <;> rfl

theorem runtime_interrupt_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : InterruptSite) (entry : st.ip = BitVec.ofNat 16 (interruptSiteOffset site))
    (image : Word) (valid : FlagsImage st.flags image) :
    Step st (interruptData st (interruptSiteVector site) 2 image) := by
  have decoded := runtime_decode_window loaded (interruptSiteOffset site) 2 entry
    (by decide) (by cases site <;> decide) (fixed_interrupt_certificate site)
  exact ⟨.interrupt (interruptSiteVector site),2,decoded,
    .interrupt (interruptSiteVector site) 2 st image valid⟩

/-- The union covers the 230 non-INT sites and the two actual INT sites in
the current static inventory. Inventory coverage does not establish that all
reachable dynamic instruction addresses belong to that inventory. -/
inductive FixedSite where
  | base : RuntimeCore.FixedSite → FixedSite
  | interrupt : InterruptSite → FixedSite
  deriving DecidableEq, Repr

def fixedSiteOffset : FixedSite → Nat
  | .base site => RuntimeCore.fixedSiteOffset site
  | .interrupt site => interruptSiteOffset site

def fixedSiteLength : FixedSite → Nat
  | .base site => RuntimeCore.fixedSiteLength site
  | .interrupt _ => 2

def fixedSiteInstruction : FixedSite → Instruction
  | .base site => .base (RuntimeCore.fixedSiteInstruction site)
  | .interrupt site => .interrupt (interruptSiteVector site)

def fixedSiteBytes (site : FixedSite) : List Nat :=
  (List.range (fixedSiteLength site)).map (fun i => binaryByte (fixedSiteOffset site+i))

theorem fixed_site_certificate (site : FixedSite) (suffix : List Nat) :
    decode (fixedSiteBytes site ++ suffix) =
      some (fixedSiteInstruction site,fixedSiteLength site) := by
  cases site with
  | base site => exact base_decode (RuntimeCore.fixed_site_certificate site suffix)
  | interrupt site => exact fixed_interrupt_certificate site suffix

/-- The actual pinned prefix selects its architectural action. The Action
premise is the explicit instruction data relation (with AF/image choices),
not an assumed BIOS return or Lisp postcondition. -/
theorem runtime_fixed_action {st out : State} (loaded : RuntimeCodeLoaded st)
    (site : FixedSite) (entry : st.ip = BitVec.ofNat 16 (fixedSiteOffset site))
    (action : Action (fixedSiteInstruction site) (fixedSiteLength site) st out) :
    Step st out := by
  have countBound : fixedSiteLength site ≤ 6 := by
    cases site with
    | base site => cases site <;> decide
    | interrupt site => cases site <;> decide
  have codeBound : fixedSiteOffset site+fixedSiteLength site ≤ 471 := by
    cases site with
    | base site => cases site <;> decide
    | interrupt site => cases site <;> decide
  have decoded := runtime_decode_window loaded (fixedSiteOffset site) (fixedSiteLength site)
    entry countBound codeBound (fixed_site_certificate site)
  exact ⟨fixedSiteInstruction site,fixedSiteLength site,decoded,action⟩

/-- The entry may be in a firmware segment. Its actual consumed IRET byte,
not a fixed interpreter address, supplies this step. -/
theorem iret_step {st : State} (decoded : decode (fetch st) = some (.iret,1)) :
    Step st (iretData st) := ⟨.iret,1,decoded,.iret 1 st⟩

end SectorLisp.X86.ArchitectureCore

#print axioms SectorLisp.X86.ArchitectureCore.base_decode
#print axioms SectorLisp.X86.ArchitectureCore.base_step_lift
#print axioms SectorLisp.X86.ArchitectureCore.base_steps_lift
#print axioms SectorLisp.X86.ArchitectureCore.core_steps_lift
#print axioms SectorLisp.X86.ArchitectureCore.base_step_restrict
#print axioms SectorLisp.X86.ArchitectureCore.core_step_exact
#print axioms SectorLisp.X86.ArchitectureCore.core_trace_exact
#print axioms SectorLisp.X86.ArchitectureCore.full_step_all_choices
#print axioms SectorLisp.X86.ArchitectureCore.full_step_exact
#print axioms SectorLisp.X86.ArchitectureCore.full_trace_exact
#print axioms SectorLisp.X86.ArchitectureCore.runtime_decode_window
#print axioms SectorLisp.X86.ArchitectureCore.fixed_interrupt_certificate
#print axioms SectorLisp.X86.ArchitectureCore.runtime_interrupt_step
#print axioms SectorLisp.X86.ArchitectureCore.fixed_site_certificate
#print axioms SectorLisp.X86.ArchitectureCore.runtime_fixed_action
#print axioms SectorLisp.X86.ArchitectureCore.iret_step
