import SectorLisp.X86.InternUntilHeads
import SectorLisp.X86.InternScanLoop
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem caller_scan_nonempty {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) : count≠0 := by
  intro equal
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- Extract the two real scan instructions from the same whole Intern
first-return run. The operational caller-depth guard survives at both
instruction boundaries, and the remaining first-return run is unchanged. -/
theorem intern_scan_caller_step {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+2 ∧
      BiosExecutionPrefix (internCallerBoundary original) 2 st (internScan2 st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internScan2 st) out world after events ∧
      InternScanStepPost st (internScan2 st) := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .scan entry
    (caller_scan_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining (internScan1 st) out world after events at tail
  have nextCode : RuntimeCodeLoaded (internScan1 st) := code
  have nextEntry : (internScan1 st).ip=215 := by
    change st.ip+1=215
    rw [entry]
    rfl
  have nextStack : (internScan1 st).regs .sp=st.regs .sp := rfl
  have nextActive : ¬internCallerBoundary original (internScan1 st) := by
    change ¬(internScan1 st).regs .sp=original.regs .sp+2
    rw [nextStack]
    exact active
  obtain ⟨secondAuxiliary,rest,secondEqual,secondGuard,secondTail⟩ :=
    intern_until_cpu_head nextCode .scanBranch nextEntry (caller_scan_nonempty nextActive tail) tail
  change BiosExecutionUntil (internCallerBoundary original) rest (internScan2 st) out world after events at secondTail
  have first : RuntimeCore.Step st (internScan1 st) :=
    ⟨auxiliary,intern_site_step code .scan entry auxiliary⟩
  have second : RuntimeCore.Step (internScan1 st) (internScan2 st) :=
    ⟨secondAuxiliary,intern_site_step nextCode .scanBranch nextEntry secondAuxiliary⟩
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 2 st (internScan2 st) world world [] :=
    .cpu active first (.cpu nextActive second (.zero _ world))
  exact ⟨rest,by omega,observedPrefix,secondTail,(intern_scan_step_execution code entry forward zero world).2.2.1⟩

private theorem caller_scan_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1)=(base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1)=BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i)=_
  rw [BitVec.add_assoc]

private theorem caller_scan_bytes_tail {before next : State} {length : Nat}
    (bytes : NulScanBytes before (length+1)) (post : InternScanStepPost before next) :
    NulScanBytes next length := by
  constructor
  · intro i inside
    rw [post.memory,post.segments,post.destination,← caller_scan_word_succ]
    exact bytes.body (i+1) (by omega)
  · rw [post.memory,post.segments,post.destination,← caller_scan_word_succ]
    exact bytes.terminal

private theorem caller_scan_compose {before next out : State} {length : Nat}
    (first : InternScanStepPost before next) (tail : InternScanLoopPost next out length) :
    InternScanLoopPost before out (length+1) := by
  refine ⟨tail.entry,?_,tail.zero,?_,tail.memory.trans first.memory,
    tail.segments.trans first.segments,tail.direction.trans first.direction,
    tail.interrupt.trans first.interrupt,tail.trap.trans first.trap⟩
  · rw [tail.destination,first.destination,← caller_scan_word_succ]
  · intro reg apart
    exact (tail.registers reg apart).trans (first.registers reg apart)

/-- Split the first-NUL scan prefix out of an arbitrary whole Intern
first-return execution. The prefix is extracted from the actual execution,
with caller-depth guards; its remaining return tail and events are retained.
No first-stop217 execution or chosen successful Intern result is a premise. -/
theorem intern_nul_scan_caller_prefix (length : Nat) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) (2*(length+1)) st next world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining next out world after events ∧
      InternScanLoopPost st next length := by
  induction length generalizing count st with
  | zero =>
    have terminal : st.memory (physical (st.segments .es) (st.regs .di))=0 := by
      simpa using bytes.terminal
    obtain ⟨remaining,equal,observedPrefix,tail,post⟩ := intern_scan_caller_step code entry forward zero active run
    have stopped : (internScan2 st).ip=217 := by simpa [terminal] using post.entry
    have result : InternScanLoopPost st (internScan2 st) 0 :=
      ⟨stopped,post.destination,post.zero.mpr terminal,post.registers,post.memory,
        post.segments,post.direction,post.interrupt,post.trap⟩
    exact ⟨internScan2 st,remaining,by omega,observedPrefix,tail,result⟩
  | succ length ih =>
    have nonzero : st.memory (physical (st.segments .es) (st.regs .di))≠BitVec.ofNat 8 0 := by
      simpa using bytes.body 0 (by omega)
    obtain ⟨remaining,equal,observedPrefix,tail,post⟩ := intern_scan_caller_step code entry forward zero active run
    have nextCode : RuntimeCodeLoaded (internScan2 st) := by
      unfold RuntimeCodeLoaded
      rw [post.memory,post.segments]
      exact code
    have nextEntry : (internScan2 st).ip=214 := by simpa [nonzero] using post.entry
    have nextZero : readByteReg (internScan2 st) .al=0 := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [post.registers .ax (by decide)]
      exact zero
    have nextActive : ¬internCallerBoundary original (internScan2 st) := by
      change ¬(internScan2 st).regs .sp=original.regs .sp+2
      rw [post.registers .sp (by decide)]
      exact active
    obtain ⟨next,rest,tailCost,tailPrefix,tailRun,tailPost⟩ := ih
      (caller_scan_bytes_tail bytes post) nextCode nextEntry (post.direction.trans forward) nextZero nextActive tail
    refine ⟨next,rest,by omega,?_,tailRun,caller_scan_compose post tailPost⟩
    have cost : 2*(length+1+1)=2+2*(length+1) := by omega
    rw [cost]
    simpa only [List.nil_append] using bios_prefix_append observedPrefix tailPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_scan_caller_step
#print axioms SectorLisp.X86.intern_nul_scan_caller_prefix
