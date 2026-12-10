import SectorLisp.AsmBinding
import SectorLisp.X86.ArchitectureCore
import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.GcStack

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive PairlisSite where
  | test | empty | argument | saveTail | parameter | argumentTail | firstCons
  | binding | environment | secondCons | newEnvironment | restoreTail | repeat
  deriving DecidableEq, Repr

def pairlisSiteOffset : PairlisSite → Nat
  | .test => 344 | .empty => 346 | .argument => 348 | .saveTail => 349
  | .parameter => 351 | .argumentTail => 353 | .firstCons => 355
  | .binding => 358 | .environment => 359 | .secondCons => 360
  | .newEnvironment => 363 | .restoreTail => 364 | .repeat => 365

def pairlisSiteLength : PairlisSite → Nat
  | .argument | .binding | .environment | .newEnvironment | .restoreTail => 1
  | .firstCons | .secondCons => 3
  | _ => 2

def pairlisSiteInstruction : PairlisSite → RuntimeCore.Instruction
  | .test => .base (.testWord .di .di)
  | .empty => .base (.base (.core (.branch .equal (BitVec.ofNat 16 56))))
  | .argument => .base (.base .lodsw)
  | .saveTail => .base (.base (.core (.push (.memory ⟨some .bx,some .di,0,.ds⟩))))
  | .parameter => .base (.base (.core (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩))))
  | .argumentTail => .base (.base (.core (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩))))
  | .firstCons => .base (.base (.core (.callRelative (BitVec.ofNat 16 65418))))
  | .binding => .base (.base (.core (.xchgReg .ax .di)))
  | .environment => .base (.base (.core (.xchgReg .ax .dx)))
  | .secondCons => .base (.base (.core (.callRelative (BitVec.ofNat 16 65413))))
  | .newEnvironment => .base (.base (.core (.xchgReg .ax .dx)))
  | .restoreTail => .base (.base (.core (.pop .di)))
  | .repeat => .jumpRelative (BitVec.ofNat 16 65513)

/-- Each consumed prefix is certified from the fixed binary. The two CALLs
save 358 and 363 respectively; their displacements really target Cons at 240. -/
theorem pairlis_site_certificate (site : PairlisSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (pairlisSiteLength site)).map
      (fun i => binaryByte (pairlisSiteOffset site+i)) ++ suffix) =
      some (pairlisSiteInstruction site,pairlisSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem pairlis_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : PairlisSite)
    (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site)) :
    ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (pairlisSiteInstruction site) (pairlisSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (pairlisSiteOffset site) (pairlisSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact pairlis_site_certificate site

theorem pairlis_site_architecture_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : PairlisSite) (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site))
    (auxiliary : Bool) : ArchitectureCore.Step st
      (RuntimeCore.execute auxiliary (pairlisSiteInstruction site) (pairlisSiteLength site) st) :=
  ArchitectureCore.base_step_lift ⟨auxiliary,pairlis_site_step loaded site entry auxiliary⟩

def pairlisTest (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (pairlisSiteInstruction .test) 2 st

def pairlisDispatch (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (pairlisSiteInstruction .empty) 2 (pairlisTest auxiliary st)

def pairlisArgument (st : State) :=
  RuntimeCore.execute false (pairlisSiteInstruction .argument) 1 st

structure PairlisControlFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  registers : after.regs = before.regs
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

theorem pairlis_test_frame (auxiliary : Bool) (st : State) :
    PairlisControlFrame st (pairlisTest auxiliary st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pairlis_dispatch_frame (auxiliary : Bool) (st : State) :
    PairlisControlFrame st (pairlisDispatch auxiliary st) := by
  unfold pairlisDispatch
  simp only [pairlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- TEST's defined ZF selects the loop solely from the actual parameter word.
The auxiliary flag is allowed to be either value. -/
theorem pairlis_test_zero (auxiliary : Bool) (st : State) :
    ((pairlisTest auxiliary st).flags.zero = true ↔ st.regs .di = 0) := by
  change (((st.regs .di &&& st.regs .di) == 0) = true) ↔ _
  have same : st.regs .di &&& st.regs .di = st.regs .di := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]
  exact beq_iff_eq

theorem pairlis_test_ip {st : State} (auxiliary : Bool) (entry : st.ip = 344) :
    (pairlisTest auxiliary st).ip = BitVec.ofNat 16 346 := by
  simp [pairlisTest,pairlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]

/-- The empty path continues to .EvCadr at 404, not to a fabricated RET. -/
theorem pairlis_dispatch_ip {st : State} (auxiliary : Bool) (entry : st.ip = 344) :
    (pairlisDispatch auxiliary st).ip =
      if (pairlisTest auxiliary st).flags.zero then BitVec.ofNat 16 404 else BitVec.ofNat 16 348 := by
  unfold pairlisDispatch
  simp only [pairlisSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds]
  rw [pairlis_test_ip auxiliary entry]
  by_cases zero : (pairlisTest auxiliary st).flags.zero = true
  · simp [zero,setIp]
  · simp [zero,setIp]

theorem pairlis_dispatch_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (pairlisDispatch auxiliary st) := by
  have testCode : RuntimeCodeLoaded (pairlisTest auxiliary st) := loaded
  exact .succ (pairlis_site_architecture_step loaded .test entry auxiliary)
    (.succ (pairlis_site_architecture_step testCode .empty
      (pairlis_test_ip auxiliary entry) false) (.zero _))

/-- The abstract NIL binding result retains the environment in DX and all
memory, while the real two instructions continue to the evaluator body. -/
theorem pairlis_empty_dispatch {semantic : AssemblyLisp.EvalState} {st : State}
    {arguments environment : Ptr} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (empty : st.regs .di = 0)
    (environmentWord : st.regs .dx = encodePtr environment) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (pairlisDispatch auxiliary st) ∧
    (pairlisDispatch auxiliary st).ip = BitVec.ofNat 16 404 ∧
    (pairlisDispatch auxiliary st).regs .dx = encodePtr environment ∧
    PairlisControlFrame st (pairlisDispatch auxiliary st) ∧
    AssemblyLisp.Pairlis semantic.data (.atom 0) arguments environment semantic.data environment := by
  have frame := pairlis_dispatch_frame auxiliary st
  refine ⟨pairlis_dispatch_steps loaded entry auxiliary,?_,
    (congrFun frame.registers .dx).trans environmentWord,frame,.nil _ _ _⟩
  rw [pairlis_dispatch_ip auxiliary entry,(pairlis_test_zero auxiliary st).mpr empty]
  rfl

/-- Forward LODSW reads the argument car from actual DS memory and leaves SI
on its cdr field. Subsequent MOV SI,[SI] reads the saved argument tail. -/
theorem pairlis_argument_words {st : State} {heap : Heap} {next : Nat}
    {arguments car cdr : Ptr} (rep : MachineHeap st heap next)
    (cell : Lisp.fetch heap arguments = some (car,cdr))
    (argumentsWord : st.regs .si = encodePtr arguments) (forward : st.flags.direction = false) :
    (pairlisArgument st).regs .ax = encodePtr car ∧
    (pairlisArgument st).regs .si = encodePtr arguments+2 ∧
    (pairlisArgument st).memory = st.memory ∧
    (pairlisArgument st).segments = st.segments ∧
    (pairlisArgument st).flags = st.flags := by
  have words : MachineCell st (encodePtr arguments) (encodePtr car) (encodePtr cdr) := by
    cases arguments with
    | atom symbol => cases cell
    | cell address => exact rep.encoded address car cdr cell
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · change loadWord st .ds (st.regs .si) = encodePtr car
    rw [argumentsWord]
    exact words.1
  · change st.regs .si+stringDelta st 2 = encodePtr arguments+2
    rw [argumentsWord]
    simp [stringDelta,forward]

theorem pairlis_argument_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (pairlisArgument st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,
    rep.heap.children,rep.heap.encoded⟩


/-- Restriction to the consumed fixed prefix exposes the actual AF choice. -/
theorem pairlis_site_decoded {st : State} (loaded : RuntimeCodeLoaded st) (site : PairlisSite)
    (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site)) :
    RuntimeCore.decode (fetch st) = some (pairlisSiteInstruction site,pairlisSiteLength site) := by
  have consumed := fetch_runtime_prefix loaded (pairlisSiteOffset site) (pairlisSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := pairlis_site_certificate site ((fetch st).drop (pairlisSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  exact window

theorem pairlis_site_cases {st out : State} (loaded : RuntimeCodeLoaded st) (site : PairlisSite)
    (entry : st.ip = BitVec.ofNat 16 (pairlisSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary
      (pairlisSiteInstruction site) (pairlisSiteLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict
    (pairlis_site_decoded loaded site entry) actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (pairlis_site_step loaded site entry auxiliary))⟩

/-- Every observed dispatch consists of the real TEST and the real JZ. No
particular undefined AF is selected to obtain the parameter branch. -/
theorem pairlis_dispatch_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (actual : ArchitectureCore.Steps 2 st out) :
    ∃ auxiliary, out = pairlisDispatch auxiliary st := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := pairlis_site_cases loaded .test entry first
    cases firstEqual
    have testCode : RuntimeCodeLoaded (pairlisTest auxiliary st) := loaded
    cases tail with
    | succ second final =>
      obtain ⟨branchAuxiliary,secondEqual⟩ :=
        pairlis_site_cases testCode .empty (pairlis_test_ip auxiliary entry) second
      cases final
      have sameAction : RuntimeCore.execute branchAuxiliary (pairlisSiteInstruction .empty) 2
          (pairlisTest auxiliary st) = pairlisDispatch auxiliary st := rfl
      exact ⟨auxiliary,secondEqual.trans sameAction⟩

/-- All actual empty-parameter dispatches retain the semantic environment and
continue to .EvCadr. The input only specifies raw arguments and code loading. -/
theorem pairlis_empty_actual_refines {semantic : AssemblyLisp.EvalState} {st out : State}
    {arguments environment : Ptr} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (empty : st.regs .di = 0)
    (environmentWord : st.regs .dx = encodePtr environment)
    (actual : ArchitectureCore.Steps 2 st out) :
    out.ip = BitVec.ofNat 16 404 ∧ out.regs .dx = encodePtr environment ∧
    PairlisControlFrame st out ∧
    AssemblyLisp.Pairlis semantic.data (.atom 0) arguments environment semantic.data environment := by
  obtain ⟨auxiliary,same⟩ := pairlis_dispatch_actual loaded entry actual
  cases same
  exact (pairlis_empty_dispatch (semantic := semantic) (arguments := arguments)
    loaded entry empty environmentWord auxiliary).2

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_site_certificate
#print axioms SectorLisp.X86.pairlis_site_step
#print axioms SectorLisp.X86.pairlis_site_architecture_step
#print axioms SectorLisp.X86.pairlis_test_frame
#print axioms SectorLisp.X86.pairlis_dispatch_frame
#print axioms SectorLisp.X86.pairlis_test_zero
#print axioms SectorLisp.X86.pairlis_test_ip
#print axioms SectorLisp.X86.pairlis_dispatch_ip
#print axioms SectorLisp.X86.pairlis_dispatch_steps
#print axioms SectorLisp.X86.pairlis_empty_dispatch
#print axioms SectorLisp.X86.pairlis_argument_words
#print axioms SectorLisp.X86.pairlis_argument_eval_memory
#print axioms SectorLisp.X86.pairlis_site_decoded
#print axioms SectorLisp.X86.pairlis_site_cases
#print axioms SectorLisp.X86.pairlis_dispatch_actual
#print axioms SectorLisp.X86.pairlis_empty_actual_refines
