import SectorLisp.X86.ApplyLambda
import SectorLisp.X86.EvalAtomDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive ApplyDispatchSite where
  | test | branch
  deriving DecidableEq, Repr

def applyDispatchSiteOffset : ApplyDispatchSite → Nat
  | .test => 334 | .branch => 336

def applyDispatchSiteInstruction : ApplyDispatchSite → RuntimeCore.Instruction
  | .test => .base (.testWord .ax .ax)
  | .branch => .base (.base (.core (.branch .notSign (BitVec.ofNat 16 65449))))

theorem apply_dispatch_site_certificate (site : ApplyDispatchSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map
      (fun i => binaryByte (applyDispatchSiteOffset site+i)) ++ suffix) =
      some (applyDispatchSiteInstruction site,2) := by
  cases site <;> cases suffix <;> rfl

theorem apply_dispatch_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : ApplyDispatchSite)
    (entry : st.ip = BitVec.ofNat 16 (applyDispatchSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (applyDispatchSiteInstruction site) 2 st) := by
  apply RuntimeCore.runtime_step_window loaded (applyDispatchSiteOffset site) 2
    entry (by decide) (by cases site <;> decide)
  exact apply_dispatch_site_certificate site

theorem apply_dispatch_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : ApplyDispatchSite)
    (entry : st.ip = BitVec.ofNat 16 (applyDispatchSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary (applyDispatchSiteInstruction site) 2 st := by
  have consumed := fetch_runtime_prefix loaded (applyDispatchSiteOffset site) 2 entry
    (by decide) (by cases site <;> decide)
  have window := apply_dispatch_site_certificate site ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact ⟨auxiliary,Option.some.inj
    (transition.symm.trans (apply_dispatch_site_step loaded site entry auxiliary))⟩

def applyTest (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (applyDispatchSiteInstruction .test) 2 st

def applyDispatch (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (applyDispatchSiteInstruction .branch) 2 (applyTest auxiliary st)

/-- The TEST has exactly the same defined flags as Eval's actual AX TEST.
Instruction address does not determine AF, ZF or SF. -/
theorem apply_test_flags (auxiliary : Bool) (st : State) :
    ((applyTest auxiliary st).flags.zero = true ↔ st.regs .ax = 0) ∧
    ((applyTest auxiliary st).flags.sign = false ↔ (st.regs .ax).toNat < 32768) :=
  eval_atom_test_flags auxiliary st

theorem apply_dispatch_frame (auxiliary : Bool) (st : State) :
    PairlisControlFrame st (applyDispatch auxiliary st) := by
  have evaluated := eval_atom_test_frame auxiliary st
  have testFrame : PairlisControlFrame st (applyTest auxiliary st) :=
    ⟨evaluated.memory,evaluated.segments,evaluated.registers,
      evaluated.direction,evaluated.interrupt,evaluated.trap⟩
  unfold applyDispatch
  simp only [applyDispatchSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  by_cases branch : conditionHolds (applyTest auxiliary st).flags .notSign = true
  · simp only [if_pos branch]
    exact ⟨testFrame.memory,testFrame.segments,testFrame.registers,
      testFrame.direction,testFrame.interrupt,testFrame.trap⟩
  · simp only [if_neg branch]
    exact ⟨testFrame.memory,testFrame.segments,testFrame.registers,
      testFrame.direction,testFrame.interrupt,testFrame.trap⟩

theorem apply_test_ip {st : State} (auxiliary : Bool) (entry : st.ip = 334) :
    (applyTest auxiliary st).ip = 336 := by
  simp [applyTest,applyDispatchSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]

/-- The actual JNS displacement targets Builtin251; the cons path falls
through to XCHG338. The branch is determined by defined SF for every AF. -/
theorem apply_dispatch_ip {st : State} (auxiliary : Bool) (entry : st.ip = 334) :
    (applyDispatch auxiliary st).ip =
      if (applyTest auxiliary st).flags.sign then BitVec.ofNat 16 338 else BitVec.ofNat 16 251 := by
  unfold applyDispatch
  simp only [applyDispatchSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds]
  rw [apply_test_ip auxiliary entry]
  by_cases sign : (applyTest auxiliary st).flags.sign = true <;> simp_all [setIp]

theorem apply_dispatch_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 334) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (applyDispatch auxiliary st) := by
  have firstCode : RuntimeCodeLoaded (applyTest auxiliary st) := loaded
  have first : ArchitectureCore.Step st (applyTest auxiliary st) :=
    ArchitectureCore.base_step_lift ⟨auxiliary,apply_dispatch_site_step loaded .test entry auxiliary⟩
  have second : ArchitectureCore.Step (applyTest auxiliary st) (applyDispatch auxiliary st) :=
    ArchitectureCore.base_step_lift ⟨false,apply_dispatch_site_step firstCode .branch
      (apply_test_ip auxiliary entry) false⟩
  exact .succ first (.succ second (.zero _))

theorem apply_dispatch_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 334) (actual : ArchitectureCore.Steps 2 st out) :
    ∃ auxiliary, out = applyDispatch auxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := apply_dispatch_site_cases loaded .test entry first
    cases firstEqual
    have firstCode : RuntimeCodeLoaded (applyTest auxiliary st) := loaded
    cases tail with
    | succ second final =>
      obtain ⟨branchAuxiliary,secondEqual⟩ := apply_dispatch_site_cases firstCode .branch
        (apply_test_ip auxiliary entry) second
      have fixed : RuntimeCore.execute branchAuxiliary (applyDispatchSiteInstruction .branch) 2
          (applyTest auxiliary st) = applyDispatch auxiliary st := rfl
      cases final
      exact ⟨auxiliary,secondEqual.trans fixed⟩

/-- A source allocated cons pointer has SF set by actual TEST. No logical
branch result or selected AF is supplied as a premise. -/
theorem apply_cell_dispatch {st : State} {heap : Heap} {next address : Nat} {tag tail : Ptr}
    (rep : MachineHeap st heap next) (cell : Lisp.fetch heap (.cell address) = some (tag,tail))
    (functionWord : st.regs .ax = encodePtr (.cell address))
    (entry : st.ip = 334) (auxiliary : Bool) : (applyDispatch auxiliary st).ip = 338 := by
  have bound : address < 8192 := by
    have domain := rep.domain address tag tail cell
    have capacity := rep.capacity
    omega
  have high : 32768 ≤ (st.regs .ax).toNat := by
    rw [functionWord,show encodePtr (.cell address) = encodeCell address from rfl,encodeCell_toNat bound]
    omega
  have sign : (applyTest auxiliary st).flags.sign = true := by
    have notFalse : (applyTest auxiliary st).flags.sign ≠ false := by
      intro falseSign
      have below := (apply_test_flags auxiliary st).2.mp falseSign
      omega
    cases flag : (applyTest auxiliary st).flags.sign <;> simp_all
  rw [apply_dispatch_ip auxiliary entry,sign]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_dispatch_site_certificate
#print axioms SectorLisp.X86.apply_dispatch_site_step
#print axioms SectorLisp.X86.apply_dispatch_site_cases
#print axioms SectorLisp.X86.apply_test_flags
#print axioms SectorLisp.X86.apply_dispatch_frame
#print axioms SectorLisp.X86.apply_test_ip
#print axioms SectorLisp.X86.apply_dispatch_ip
#print axioms SectorLisp.X86.apply_dispatch_steps
#print axioms SectorLisp.X86.apply_dispatch_actual
#print axioms SectorLisp.X86.apply_cell_dispatch
