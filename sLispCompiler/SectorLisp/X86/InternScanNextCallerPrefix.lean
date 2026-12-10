import SectorLisp.X86.InternScanCallerPrefix
import SectorLisp.X86.InternCandidateSkip

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem next_candidate_nonempty {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) : count≠0 := by
  intro equal
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- JMP217 is extracted from the observed whole first-return execution;
its target is197 and the same return tail survives unchanged. -/
theorem intern_candidate_jump_caller_head {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=217)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (internCallerBoundary original) 1 st (internCandidateJump st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internCandidateJump st) out world after events ∧
      (internCandidateJump st).ip=197 := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .nextCandidate entry
    (next_candidate_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining (internCandidateJump st) out world after events at tail
  have actual : RuntimeCore.Step st (internCandidateJump st) :=
    ⟨auxiliary,intern_site_step code .nextCandidate entry auxiliary⟩
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,
    (intern_candidate_jump_execution code entry world).2.2.1⟩

private theorem scan_candidate_jump_frame (st : State) (displacement : Word) :
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).regs = st.regs ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).memory = st.memory ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).segments = st.segments ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).flags = st.flags :=
  ⟨rfl,rfl,rfl,rfl⟩

structure InternCandidateScanPost (before out : State) (length : Nat) : Prop where
  entry : out.ip=197
  destination : out.regs .di=before.regs .di+BitVec.ofNat 16 (length+1)
  zero : out.flags.zero=true
  registers : ∀ reg, reg≠.di → out.regs reg=before.regs reg
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- The rejected-candidate scan and next-candidate jump are cut from the
same arbitrary finite caller-return execution. Its computed scan cost is
an output; the remaining ordered search/return execution is retained. -/
theorem intern_candidate_scan_caller_prefix (length : Nat) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+1+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) (2*(length+1)+1) st next world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining next out world after events ∧
      InternCandidateScanPost st next length := by
  obtain ⟨scanned,scanRemaining,scanCost,scanPrefix,scanTail,scanPost⟩ :=
    intern_nul_scan_caller_prefix length bytes code entry forward zero active run
  have scanCode : RuntimeCodeLoaded scanned := by
    unfold RuntimeCodeLoaded
    rw [scanPost.memory,scanPost.segments]
    exact code
  have scanActive : ¬internCallerBoundary original scanned := by
    change ¬scanned.regs .sp=original.regs .sp+2
    rw [scanPost.registers .sp (by decide)]
    exact active
  obtain ⟨remaining,jumpCost,jumpPrefix,tail,target⟩ :=
    intern_candidate_jump_caller_head scanCode scanPost.entry scanActive scanTail
  have jumpFrame := scan_candidate_jump_frame scanned (BitVec.ofNat 16 65514)
  have post : InternCandidateScanPost st (internCandidateJump scanned) length := by
    refine ⟨target,(congrFun jumpFrame.1 .di).trans scanPost.destination,
      (congrArg (fun flags => flags.zero) jumpFrame.2.2.2).trans scanPost.zero,?_,
      jumpFrame.2.1.trans scanPost.memory,jumpFrame.2.2.1.trans scanPost.segments,
      (congrArg (fun flags => flags.direction) jumpFrame.2.2.2).trans scanPost.direction,
      (congrArg (fun flags => flags.interrupt) jumpFrame.2.2.2).trans scanPost.interrupt,
      (congrArg (fun flags => flags.trap) jumpFrame.2.2.2).trans scanPost.trap⟩
    intro reg notDi
    exact (congrFun jumpFrame.1 reg).trans (scanPost.registers reg notDi)
  refine ⟨internCandidateJump scanned,remaining,by omega,?_,tail,post⟩
  simpa only [List.nil_append] using bios_prefix_append scanPrefix jumpPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_candidate_jump_caller_head
#print axioms SectorLisp.X86.intern_candidate_scan_caller_prefix
