import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive InternPreparationSite where
  | lengthStart | subtractStart | includeNul | resetCandidate
  deriving DecidableEq, Repr

def internPreparationOffset : InternPreparationSite → Nat
  | .lengthStart => 190 | .subtractStart => 192 | .includeNul => 194 | .resetCandidate => 195

def internPreparationLength : InternPreparationSite → Nat
  | .includeNul => 1 | _ => 2

def internPreparationInstruction : InternPreparationSite → RuntimeCore.Instruction
  | .lengthStart => .base (.base (.core (.mov (.reg .bp) (.reg .di))))
  | .subtractStart => .base (.base (.core (.alu .sub (.reg .bp) (.reg .cx))))
  | .includeNul => .base (.incWord .bp)
  | .resetCandidate => .base (.xorWord .di .di)

theorem intern_preparation_certificate (site : InternPreparationSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (internPreparationLength site)).map
      (fun i => binaryByte (internPreparationOffset site+i)) ++ suffix) =
      some (internPreparationInstruction site,internPreparationLength site) := by
  cases site <;> cases suffix <;> rfl

private theorem preparation_site_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : InternPreparationSite) (entry : st.ip = BitVec.ofNat 16 (internPreparationOffset site))
    (auxiliary : Bool) : RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (internPreparationInstruction site) (internPreparationLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (internPreparationOffset site) (internPreparationLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact intern_preparation_certificate site

private theorem preparation_site_cases {st out : State} (loaded : RuntimeCodeLoaded st)
    (site : InternPreparationSite) (entry : st.ip = BitVec.ofNat 16 (internPreparationOffset site))
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out = RuntimeCore.execute auxiliary (internPreparationInstruction site) (internPreparationLength site) st := by
  have consumed := fetch_runtime_prefix loaded (internPreparationOffset site) (internPreparationLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := intern_preparation_certificate site ((fetch st).drop (internPreparationLength site))
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (preparation_site_step loaded site entry auxiliary))⟩

def internPreparation1 (st : State) := RuntimeCore.execute false (internPreparationInstruction .lengthStart) 2 st
def internPreparation2 (st : State) := RuntimeCore.execute false (internPreparationInstruction .subtractStart) 2 (internPreparation1 st)
def internPreparation3 (st : State) := RuntimeCore.execute false (internPreparationInstruction .includeNul) 1 (internPreparation2 st)
def internPreparation4 (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (internPreparationInstruction .resetCandidate) 2 (internPreparation3 st)

macro "intern_preparation_simp" : tactic => `(tactic|
  simp [internPreparation1,internPreparation2,internPreparation3,internPreparation4,
    internPreparationInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,readOperand,writeOperand,aluResult,incWordData,wordXorData,
    wordLogicFlags,setReg,setFlags,setIp])

structure InternPreparationPost (before out : State) : Prop where
  entry : out.ip = 197
  countWord : out.regs .bp = before.regs .di-before.regs .cx+1
  candidateWord : out.regs .di = 0
  registers : ∀ reg, reg ≠ .bp → reg ≠ .di → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem preparation_ips {st : State} (entry : st.ip = 190) (auxiliary : Bool) :
    (internPreparation1 st).ip = 192 ∧ (internPreparation2 st).ip = 194 ∧
    (internPreparation3 st).ip = 195 ∧ (internPreparation4 auxiliary st).ip = 197 := by
  have first : (internPreparation1 st).ip = st.ip+2 := rfl
  have second : (internPreparation2 st).ip = (internPreparation1 st).ip+2 := rfl
  have third : (internPreparation3 st).ip = (internPreparation2 st).ip+1 := rfl
  have fourth : (internPreparation4 auxiliary st).ip = (internPreparation3 st).ip+2 := rfl
  rw [first,entry] at second
  rw [second] at third
  rw [third] at fourth
  exact ⟨by rw [first,entry]; rfl,by rw [second]; rfl,by rw [third]; rfl,by rw [fourth]; rfl⟩

theorem intern_preparation_post {st : State} (entry : st.ip = 190) (auxiliary : Bool) :
    InternPreparationPost st (internPreparation4 auxiliary st) := by
  refine ⟨(preparation_ips entry auxiliary).2.2.2,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · intern_preparation_simp
  · intern_preparation_simp
  · intro reg notBp notDi
    simp [internPreparation1,internPreparation2,internPreparation3,internPreparation4,
      internPreparationInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,readOperand,writeOperand,aluResult,incWordData,wordXorData,
      setReg,setFlags,setIp,notBp,notDi]

/-- The actual BP count is token length plus its terminating NUL. Both the
scratch finish and count must fit the full16-bit range; no wrap or zero count
is silently accepted as a successful string comparison. -/
theorem intern_preparation_count {st out : State} {start length : Nat}
    (post : InternPreparationPost st out)
    (scratchStart : (st.regs .cx).toNat = start) (scratchFinish : (st.regs .di).toNat = start+length)
    (countBound : length+1 < 65536) : (out.regs .bp).toNat = length+1 := by
  have startBound := (st.regs .cx).isLt
  have finishBound := (st.regs .di).isLt
  have difference : (st.regs .di-st.regs .cx).toNat = length := by
    simp only [BitVec.toNat_sub,scratchStart,scratchFinish]
    omega
  rw [post.countWord]
  simp only [BitVec.toNat_add,difference,show (1 : Word).toNat=1 from by decide]
  omega

/-- Actual four-instruction preparation after PUSH CX189 consumes MOV190,
SUB192, INC194 and XOR195, entering the candidate loop197. All memory,
segments, other registers and DF/IF/TF survive every admitted XOR AF. This
proves the count/reset path only: the real PUSH189, saved token word, ordered
whole search and new-name copy still need their own resource/frame proofs. -/
theorem intern_preparation_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 190) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 4 st (internPreparation4 auxiliary st) ∧
      BiosExecution 4 st (internPreparation4 auxiliary st) world world [] ∧
      RuntimeCodeLoaded (internPreparation4 auxiliary st) ∧
      InternPreparationPost st (internPreparation4 auxiliary st) ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual →
        ∃ actualAuxiliary, actual = internPreparation4 actualAuxiliary st ∧
          BiosExecution 4 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ InternPreparationPost st actual) := by
  have ips := preparation_ips entry auxiliary
  have code1 : RuntimeCodeLoaded (internPreparation1 st) := loaded
  have code2 : RuntimeCodeLoaded (internPreparation2 st) := loaded
  have code3 : RuntimeCodeLoaded (internPreparation3 st) := loaded
  have makeRun : ∀ choice, RuntimeCore.Steps 4 st (internPreparation4 choice st) := by
    intro choice
    exact .succ ⟨false,preparation_site_step loaded .lengthStart entry false⟩
      (.succ ⟨false,preparation_site_step code1 .subtractStart ips.1 false⟩
        (.succ ⟨false,preparation_site_step code2 .includeNul ips.2.1 false⟩
          (.succ ⟨choice,preparation_site_step code3 .resetCandidate ips.2.2.1 choice⟩ (.zero _))))
  have outCode : ∀ choice, RuntimeCodeLoaded (internPreparation4 choice st) := by
    intro choice
    exact loaded
  refine ⟨ArchitectureCore.base_steps_lift (makeRun auxiliary),bios_execution_base_steps (makeRun auxiliary) world,
    outCode auxiliary,intern_preparation_post entry auxiliary,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    obtain ⟨choice,same⟩ := preparation_site_cases loaded .lengthStart entry first
    have fixed : RuntimeCore.execute choice (internPreparationInstruction .lengthStart) 2 st = internPreparation1 st := rfl
    have equal := same.trans fixed
    cases equal
    cases tail with
    | succ second tail =>
      obtain ⟨choice,same⟩ := preparation_site_cases code1 .subtractStart ips.1 second
      have fixed : RuntimeCore.execute choice (internPreparationInstruction .subtractStart) 2 (internPreparation1 st) = internPreparation2 st := rfl
      have equal := same.trans fixed
      cases equal
      cases tail with
      | succ third tail =>
        obtain ⟨choice,same⟩ := preparation_site_cases code2 .includeNul ips.2.1 third
        have fixed : RuntimeCore.execute choice (internPreparationInstruction .includeNul) 1 (internPreparation2 st) = internPreparation3 st := rfl
        have equal := same.trans fixed
        cases equal
        cases tail with
        | succ fourth final =>
          obtain ⟨choice,same⟩ := preparation_site_cases code3 .resetCandidate ips.2.2.1 fourth
          cases final
          have equal : actual = internPreparation4 choice st := same
          subst actual
          exact ⟨choice,rfl,bios_execution_base_steps (makeRun choice) world,outCode choice,intern_preparation_post entry choice⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_preparation_certificate
#print axioms SectorLisp.X86.intern_preparation_post
#print axioms SectorLisp.X86.intern_preparation_count
#print axioms SectorLisp.X86.intern_preparation_execution
