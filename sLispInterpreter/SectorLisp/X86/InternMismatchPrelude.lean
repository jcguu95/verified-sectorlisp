import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive InternMismatchSite where
  | branch | decrement | clear
  deriving DecidableEq, Repr

def internMismatchSiteOffset : InternMismatchSite → Nat
  | .branch => 209 | .decrement => 211 | .clear => 212

def internMismatchSiteLength : InternMismatchSite → Nat
  | .branch => 2 | .decrement => 1 | .clear => 2

def internMismatchSiteInstruction : InternMismatchSite → RuntimeCore.Instruction
  | .branch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 10))))
  | .decrement => .base (.decWord .di)
  | .clear => .base (.xorWord .ax .ax)

private theorem mismatch_site_certificate (site : InternMismatchSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (internMismatchSiteLength site)).map
      (fun i => binaryByte (internMismatchSiteOffset site+i)) ++ suffix) =
      some (internMismatchSiteInstruction site,internMismatchSiteLength site) := by
  cases site <;> cases suffix <;> rfl

private theorem mismatch_site_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : InternMismatchSite) (entry : st.ip = BitVec.ofNat 16 (internMismatchSiteOffset site))
    (auxiliary : Bool) : RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (internMismatchSiteInstruction site) (internMismatchSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (internMismatchSiteOffset site) (internMismatchSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact mismatch_site_certificate site

private theorem mismatch_site_cases {st out : State} (loaded : RuntimeCodeLoaded st)
    (site : InternMismatchSite) (entry : st.ip = BitVec.ofNat 16 (internMismatchSiteOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary (internMismatchSiteInstruction site) (internMismatchSiteLength site) st := by
  have consumed := fetch_runtime_prefix loaded (internMismatchSiteOffset site) (internMismatchSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := mismatch_site_certificate site ((fetch st).drop (internMismatchSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (mismatch_site_step loaded site entry auxiliary))⟩

def internMismatchPrep1 (st : State) :=
  RuntimeCore.execute false (internMismatchSiteInstruction .branch) 2 st
def internMismatchPrep2 (st : State) :=
  RuntimeCore.execute false (internMismatchSiteInstruction .decrement) 1 (internMismatchPrep1 st)
def internMismatchPrep3 (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (internMismatchSiteInstruction .clear) 2 (internMismatchPrep2 st)

macro "intern_mismatch_prep_simp" : tactic => `(tactic|
  simp_all [internMismatchPrep1,internMismatchPrep2,internMismatchPrep3,internMismatchSiteInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
    conditionHolds,decWordData,wordXorData,wordLogicFlags,aluFlags,setReg,setFlags,setIp])

structure InternMismatchPrepPost (before out : State) : Prop where
  entry : out.ip = 214
  destination : out.regs .di = before.regs .di-1
  ax : out.regs .ax = 0
  accumulator : readByteReg out .al = 0
  registers : ∀ reg, reg ≠ .di → reg ≠ .ax → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem mismatch_prep_ips {st : State} (entry : st.ip = 209) (different : st.flags.zero = false)
    (auxiliary : Bool) :
    (internMismatchPrep1 st).ip = 211 ∧ (internMismatchPrep2 st).ip = 212 ∧
      (internMismatchPrep3 auxiliary st).ip = 214 := by
  have first : (internMismatchPrep1 st).ip = st.ip+2 := by
    simp [internMismatchPrep1,internMismatchSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,different,setIp]
  have second : (internMismatchPrep2 st).ip = (internMismatchPrep1 st).ip+1 := rfl
  have third : (internMismatchPrep3 auxiliary st).ip = (internMismatchPrep2 st).ip+2 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [first,entry]
    rfl
  · rw [second,first,entry]
    rfl
  · rw [third,second,first,entry]
    rfl

/-- The actual JE fallthrough, DEC DI and XOR AX,AX prepare a first-NUL
scan: DI returns to the differing byte and AL is zero. XOR's AF remains
arbitrary. All caller words, memory, segments, other registers and control
flags are retained; the following SCASB/JNE loop is a separate proof. -/
theorem intern_mismatch_prep_post {st : State} (entry : st.ip = 209)
    (different : st.flags.zero = false) (auxiliary : Bool) :
    InternMismatchPrepPost st (internMismatchPrep3 auxiliary st) := by
  have ips := mismatch_prep_ips entry different auxiliary
  have axZero : (internMismatchPrep3 auxiliary st).regs .ax = 0 := by
    intern_mismatch_prep_simp
  refine ⟨ips.2.2,?_,axZero,?_,?_,?_,?_,?_,?_,?_⟩
  · intern_mismatch_prep_simp
  · simp [readByteReg,byteRegWord,byteRegHigh,axZero]
  · intro reg notDi notAx
    intern_mismatch_prep_simp
  · intern_mismatch_prep_simp
  · intern_mismatch_prep_simp
  · intern_mismatch_prep_simp
  · intern_mismatch_prep_simp
  · intern_mismatch_prep_simp

/-- Three real fixed instructions at209,211,212 lead to scan214 for every
admitted XOR AF choice, with no BIOS events. The input false ZF is supplied
by the preceding concrete mismatch theorem, not by a Lisp result oracle. -/
theorem intern_mismatch_prep_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 209) (different : st.flags.zero = false) (world : BiosWorld) :
    ∃ out, ArchitectureCore.Steps 3 st out ∧ BiosExecution 3 st out world world [] ∧
      InternMismatchPrepPost st out ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual →
        BiosExecution 3 st actual world world [] ∧ InternMismatchPrepPost st actual) := by
  have firstMemory : (internMismatchPrep1 st).memory = st.memory := by intern_mismatch_prep_simp
  have firstSegments : (internMismatchPrep1 st).segments = st.segments := by intern_mismatch_prep_simp
  have secondMemory : (internMismatchPrep2 st).memory = st.memory := by intern_mismatch_prep_simp
  have secondSegments : (internMismatchPrep2 st).segments = st.segments := by intern_mismatch_prep_simp
  have firstCode : RuntimeCodeLoaded (internMismatchPrep1 st) := by
    unfold RuntimeCodeLoaded
    rw [firstMemory,firstSegments]
    exact loaded
  have secondCode : RuntimeCodeLoaded (internMismatchPrep2 st) := by
    unfold RuntimeCodeLoaded
    rw [secondMemory,secondSegments]
    exact loaded
  have ips := mismatch_prep_ips entry different false
  have trace : ∀ auxiliary, RuntimeCore.Steps 3 st (internMismatchPrep3 auxiliary st) := by
    intro auxiliary
    exact .succ ⟨false,mismatch_site_step loaded .branch entry false⟩
      (.succ ⟨false,mismatch_site_step firstCode .decrement ips.1 false⟩
        (.succ ⟨auxiliary,mismatch_site_step secondCode .clear ips.2.1 auxiliary⟩ (.zero _)))
  refine ⟨internMismatchPrep3 false st,ArchitectureCore.base_steps_lift (trace false),
    bios_execution_base_steps (trace false) world,intern_mismatch_prep_post entry different false,?_⟩
  intro actual observed
  cases observed with
  | succ first rest =>
    obtain ⟨firstAuxiliary,firstEqual⟩ := mismatch_site_cases loaded .branch entry first
    have firstFixed : RuntimeCore.execute firstAuxiliary (internMismatchSiteInstruction .branch) 2 st = internMismatchPrep1 st := rfl
    have firstSame := firstEqual.trans firstFixed
    cases firstSame
    cases rest with
    | succ second last =>
      obtain ⟨secondAuxiliary,secondEqual⟩ := mismatch_site_cases firstCode .decrement ips.1 second
      have secondFixed : RuntimeCore.execute secondAuxiliary (internMismatchSiteInstruction .decrement) 1 (internMismatchPrep1 st) =
          internMismatchPrep2 st := rfl
      have secondSame := secondEqual.trans secondFixed
      cases secondSame
      cases last with
      | succ third final =>
        obtain ⟨auxiliary,thirdEqual⟩ := mismatch_site_cases secondCode .clear ips.2.1 third
        cases final
        rw [thirdEqual]
        exact ⟨bios_execution_base_steps (trace auxiliary) world,intern_mismatch_prep_post entry different auxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_mismatch_prep_post
#print axioms SectorLisp.X86.intern_mismatch_prep_execution
