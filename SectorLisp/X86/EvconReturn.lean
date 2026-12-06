import SectorLisp.X86.EvconFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive EvconReturnSite where
  | restore | test | branch | skip | selected
  deriving DecidableEq, Repr

def evconReturnSiteOffset : EvconReturnSite → Nat
  | .restore => 397 | .test => 398 | .branch => 400 | .skip => 388 | .selected => 402

def evconReturnSiteLength : EvconReturnSite → Nat
  | .restore => 1 | _ => 2

def evconReturnSiteInstruction : EvconReturnSite → RuntimeCore.Instruction
  | .restore => .base (.base (.core (.pop .di)))
  | .test => .base (.testWord .ax .ax)
  | .branch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 65522))))
  | .skip => .base (.base (.core (.mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))))
  | .selected => .base (.base (.core (.push (.memory ⟨some .di,none,0,.ds⟩))))

theorem evcon_return_site_certificate (site : EvconReturnSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (evconReturnSiteLength site)).map
      (fun i => binaryByte (evconReturnSiteOffset site+i)) ++ suffix) =
      some (evconReturnSiteInstruction site,evconReturnSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem evcon_return_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvconReturnSite)
    (entry : st.ip = BitVec.ofNat 16 (evconReturnSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (evconReturnSiteOffset site) (evconReturnSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact evcon_return_site_certificate site

theorem evcon_return_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : EvconReturnSite)
    (entry : st.ip = BitVec.ofNat 16 (evconReturnSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) st := by
  have consumed := fetch_runtime_prefix loaded (evconReturnSiteOffset site) (evconReturnSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have window := evcon_return_site_certificate site ((fetch st).drop (evconReturnSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (evcon_return_site_step loaded site entry auxiliary))⟩

def evconRestore (st : State) := RuntimeCore.execute false (evconReturnSiteInstruction .restore) 1 st
def evconPredicateTest (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (evconReturnSiteInstruction .test) 2 (evconRestore st)
def evconReturnDispatch (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (evconReturnSiteInstruction .branch) 2 (evconPredicateTest auxiliary st)

structure EvconReturnFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  clauses : after.regs .di = loadWord before .ss (before.regs .sp)
  stack : after.regs .sp = before.regs .sp+2
  registers : ∀ reg, reg ≠ .di → reg ≠ .sp → after.regs reg = before.regs reg
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

theorem evcon_return_frame (auxiliary : Bool) (st : State) : EvconReturnFrame st (evconReturnDispatch auxiliary st) := by
  have tested := eval_atom_test_frame auxiliary (evconRestore st)
  have generic : ∀ target : Word, EvconReturnFrame st (setIp (evconPredicateTest auxiliary st) target) := by
    intro target
    refine ⟨tested.memory,tested.segments,?_,?_,?_,tested.direction,tested.interrupt,tested.trap⟩
    · exact congrFun tested.registers .di
    · exact congrFun tested.registers .sp
    · intro reg apartDi apartSp
      change (evalAtomTest auxiliary (evconRestore st)).regs reg = st.regs reg
      rw [congrFun tested.registers reg]
      simp [evconRestore,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
        FullCore.execute,SectorLisp.X86.execute,setReg,setIp,apartDi,apartSp]
  unfold evconReturnDispatch
  simp only [evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  by_cases branch : conditionHolds (evconPredicateTest auxiliary st).flags .equal = true
  · simp only [if_pos branch]
    exact generic _
  · simp only [if_neg branch]
    exact generic _

/-- The real POP reads the saved clauses word; it does not affect TEST's AX.
ZF is defined solely by the actual predicate result, for either TEST AF. -/
theorem evcon_return_zero (auxiliary : Bool) (st : State) :
    ((evconPredicateTest auxiliary st).flags.zero = true ↔ st.regs .ax = 0) := by
  have flags := eval_atom_test_flags auxiliary (evconRestore st)
  have ax : (evconRestore st).regs .ax = st.regs .ax := rfl
  simpa only [evalAtomTest,evalAtomSiteInstruction,evalAtomSiteLength,evconPredicateTest,evconReturnSiteInstruction,ax] using flags.1

private theorem evcon_return_ips {st : State} (entry : st.ip = 397) (auxiliary : Bool) :
    (evconRestore st).ip = 398 ∧ (evconPredicateTest auxiliary st).ip = 400 := by
  simp [evconRestore,evconPredicateTest,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
    FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide

/-- JZ400 has displacement−14, selecting skip388 or selected402 from the
actual predicate zero flag. No semantic branch outcome is a premise. -/
theorem evcon_return_ip {st : State} (entry : st.ip = 397) (auxiliary : Bool) :
    (evconReturnDispatch auxiliary st).ip =
      if st.regs .ax = 0 then BitVec.ofNat 16 388 else BitVec.ofNat 16 402 := by
  unfold evconReturnDispatch
  simp only [evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds]
  rw [(evcon_return_ips entry auxiliary).2]
  by_cases zero : st.regs .ax = 0
  · simp [(evcon_return_zero auxiliary st).mpr zero,zero,setIp]
  · have nonzero : (evconPredicateTest auxiliary st).flags.zero = false := by
      cases flag : (evconPredicateTest auxiliary st).flags.zero with
      | false => rfl
      | true => exact False.elim (zero ((evcon_return_zero auxiliary st).mp flag))
    have canonicalZero : ¬ st.regs .ax = BitVec.ofNat 16 0 := by
      simpa only [show (0 : Word) = BitVec.ofNat 16 0 from by decide] using zero
    simp [nonzero,canonicalZero,setIp]

theorem evcon_return_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397) (auxiliary : Bool) :
    ArchitectureCore.Steps 3 st (evconReturnDispatch auxiliary st) := by
  have firstCode : RuntimeCodeLoaded (evconRestore st) := loaded
  have secondCode : RuntimeCodeLoaded (evconPredicateTest auxiliary st) := firstCode
  have ips := evcon_return_ips entry auxiliary
  exact .succ (ArchitectureCore.base_step_lift ⟨false,evcon_return_site_step loaded .restore entry false⟩)
    (.succ (ArchitectureCore.base_step_lift ⟨auxiliary,evcon_return_site_step firstCode .test ips.1 auxiliary⟩)
      (.succ (ArchitectureCore.base_step_lift ⟨false,evcon_return_site_step secondCode .branch ips.2 false⟩) (.zero _)))

/-- Every observed three-step return prefix is classified by the actual TEST
choice; the preceding POP and following JZ do not consume an AF choice. -/
theorem evcon_return_actual {st out : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 397)
    (actual : ArchitectureCore.Steps 3 st out) : ∃ auxiliary, out = evconReturnDispatch auxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨restoreAuxiliary,firstEqual⟩ := evcon_return_site_cases loaded .restore entry first
    have fixedFirst : RuntimeCore.execute restoreAuxiliary (evconReturnSiteInstruction .restore) 1 st = evconRestore st := rfl
    have sameFirst := firstEqual.trans fixedFirst
    cases sameFirst
    have firstCode : RuntimeCodeLoaded (evconRestore st) := loaded
    cases tail with
    | succ second tail =>
      obtain ⟨auxiliary,secondEqual⟩ := evcon_return_site_cases firstCode .test (evcon_return_ips entry false).1 second
      cases secondEqual
      have secondCode : RuntimeCodeLoaded (evconPredicateTest auxiliary st) := firstCode
      cases tail with
      | succ third final =>
        obtain ⟨branchAuxiliary,thirdEqual⟩ := evcon_return_site_cases secondCode .branch (evcon_return_ips entry auxiliary).2 third
        have fixedThird : RuntimeCore.execute branchAuxiliary (evconReturnSiteInstruction .branch) 2
            (evconPredicateTest auxiliary st) = evconReturnDispatch auxiliary st := rfl
        cases final
        exact ⟨auxiliary,thirdEqual.trans fixedThird⟩

/-- The changed SP/DI and TEST flags require a fresh state-indexed heap proof;
all physical heap/atomic bytes, frontier and BP cache are retained. -/
theorem evcon_return_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (auxiliary : Bool) : EvalMemoryRep semantic (evconReturnDispatch auxiliary st) := by
  have frame := evcon_return_frame auxiliary st
  refine ⟨?_,?_,(frame.registers .bp (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (frame.registers .cx (by decide) (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr cell
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr cell
  · intro symbol car cdr cell
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr cell

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_return_site_certificate
#print axioms SectorLisp.X86.evcon_return_site_step
#print axioms SectorLisp.X86.evcon_return_site_cases
#print axioms SectorLisp.X86.evcon_return_frame
#print axioms SectorLisp.X86.evcon_return_zero
#print axioms SectorLisp.X86.evcon_return_ip
#print axioms SectorLisp.X86.evcon_return_steps
#print axioms SectorLisp.X86.evcon_return_actual
#print axioms SectorLisp.X86.evcon_return_eval_memory
