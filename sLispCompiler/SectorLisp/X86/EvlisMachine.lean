import SectorLisp.AsmBinding
import SectorLisp.X86.ArchitectureCore
import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.GcStack

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive EvlisSite where
  | test | empty | returnValue | returnCaller
  deriving DecidableEq, Repr

def evlisSiteOffset : EvlisSite → Nat
  | .test => 223 | .empty => 225 | .returnValue => 249 | .returnCaller => 250

def evlisSiteLength : EvlisSite → Nat
  | .test | .empty => 2
  | _ => 1

def evlisSiteInstruction : EvlisSite → RuntimeCore.Instruction
  | .test => .base (.testWord .di .di)
  | .empty => .base (.base (.core (.branch .equal (BitVec.ofNat 16 22))))
  | .returnValue => .base (.base (.core (.xchgReg .ax .di)))
  | .returnCaller => .base (.base (.core .ret))

/-- Each consumed prefix is certified from the fixed binary: TEST/JZ and
the shared XCHG/RET tail reached by NIL Evlis. -/
theorem evlis_site_certificate (site : EvlisSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (evlisSiteLength site)).map
      (fun i => binaryByte (evlisSiteOffset site+i)) ++ suffix) =
      some (evlisSiteInstruction site,evlisSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem evlis_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvlisSite)
    (entry : st.ip = BitVec.ofNat 16 (evlisSiteOffset site)) :
    ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (evlisSiteInstruction site) (evlisSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (evlisSiteOffset site) (evlisSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact evlis_site_certificate site

theorem evlis_site_architecture_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : EvlisSite) (entry : st.ip = BitVec.ofNat 16 (evlisSiteOffset site))
    (auxiliary : Bool) : ArchitectureCore.Step st
      (RuntimeCore.execute auxiliary (evlisSiteInstruction site) (evlisSiteLength site) st) :=
  ArchitectureCore.base_step_lift ⟨auxiliary,evlis_site_step loaded site entry auxiliary⟩

def evlisTest (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (evlisSiteInstruction .test) 2 st

def evlisDispatch (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (evlisSiteInstruction .empty) 2 (evlisTest auxiliary st)

structure EvlisControlFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  registers : after.regs = before.regs
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

theorem evlis_test_frame (auxiliary : Bool) (st : State) :
    EvlisControlFrame st (evlisTest auxiliary st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem evlis_dispatch_frame (auxiliary : Bool) (st : State) :
    EvlisControlFrame st (evlisDispatch auxiliary st) := by
  unfold evlisDispatch
  simp only [evlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- TEST's defined ZF selects the loop solely from the actual argument word.
The auxiliary flag is allowed to be either value. -/
theorem evlis_test_zero (auxiliary : Bool) (st : State) :
    ((evlisTest auxiliary st).flags.zero = true ↔ st.regs .di = 0) := by
  change (((st.regs .di &&& st.regs .di) == 0) = true) ↔ _
  have same : st.regs .di &&& st.regs .di = st.regs .di := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]
  exact beq_iff_eq

theorem evlis_test_ip {st : State} (auxiliary : Bool) (entry : st.ip = 223) :
    (evlisTest auxiliary st).ip = BitVec.ofNat 16 225 := by
  simp [evlisTest,evlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]

/-- The empty path reaches the actual shared XCHG/RET tail at249. -/
theorem evlis_dispatch_ip {st : State} (auxiliary : Bool) (entry : st.ip = 223) :
    (evlisDispatch auxiliary st).ip =
      if (evlisTest auxiliary st).flags.zero then BitVec.ofNat 16 249 else BitVec.ofNat 16 227 := by
  unfold evlisDispatch
  simp only [evlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds]
  rw [evlis_test_ip auxiliary entry]
  by_cases zero : (evlisTest auxiliary st).flags.zero = true <;> simp_all [setIp]

theorem evlis_dispatch_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (evlisDispatch auxiliary st) := by
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary st) := loaded
  exact .succ (evlis_site_architecture_step loaded .test entry auxiliary)
    (.succ (evlis_site_architecture_step testCode .empty
      (evlis_test_ip auxiliary entry) false) (.zero _))

/-- Restriction to the consumed fixed prefix exposes the actual AF choice. -/
theorem evlis_site_decoded {st : State} (loaded : RuntimeCodeLoaded st) (site : EvlisSite)
    (entry : st.ip = BitVec.ofNat 16 (evlisSiteOffset site)) :
    RuntimeCore.decode (fetch st) = some (evlisSiteInstruction site,evlisSiteLength site) := by
  have consumed := fetch_runtime_prefix loaded (evlisSiteOffset site) (evlisSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := evlis_site_certificate site ((fetch st).drop (evlisSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  exact window

theorem evlis_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : EvlisSite)
    (entry : st.ip = BitVec.ofNat 16 (evlisSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary
      (evlisSiteInstruction site) (evlisSiteLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict
    (evlis_site_decoded loaded site entry) actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (evlis_site_step loaded site entry auxiliary))⟩

/-- Every observed dispatch consists of the real TEST and the real JZ. No
particular undefined AF is selected to obtain the argument branch. -/
theorem evlis_dispatch_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (actual : ArchitectureCore.Steps 2 st out) :
    ∃ auxiliary, out = evlisDispatch auxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := evlis_site_cases loaded .test entry first
    cases firstEqual
    have testCode : RuntimeCodeLoaded (evlisTest auxiliary st) := loaded
    cases tail with
    | succ second final =>
      obtain ⟨branchAuxiliary,secondEqual⟩ :=
        evlis_site_cases testCode .empty (evlis_test_ip auxiliary entry) second
      cases final
      have sameAction : RuntimeCore.execute branchAuxiliary (evlisSiteInstruction .empty) 2
          (evlisTest auxiliary st) = evlisDispatch auxiliary st := rfl
      exact ⟨auxiliary,secondEqual.trans sameAction⟩


end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_site_certificate
#print axioms SectorLisp.X86.evlis_site_step
#print axioms SectorLisp.X86.evlis_site_architecture_step
#print axioms SectorLisp.X86.evlis_test_frame
#print axioms SectorLisp.X86.evlis_dispatch_frame
#print axioms SectorLisp.X86.evlis_test_zero
#print axioms SectorLisp.X86.evlis_test_ip
#print axioms SectorLisp.X86.evlis_dispatch_ip
#print axioms SectorLisp.X86.evlis_dispatch_steps
#print axioms SectorLisp.X86.evlis_site_decoded
#print axioms SectorLisp.X86.evlis_site_cases
#print axioms SectorLisp.X86.evlis_dispatch_actual
