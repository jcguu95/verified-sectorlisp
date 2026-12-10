import SectorLisp.X86.InternScanStep
import SectorLisp.X86.SymbolRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The actual ES:DI bytes up to the first NUL. No output state or scan
termination is assumed; offsets use the CPU's modular word addition. -/
structure NulScanBytes (st : State) (count : Nat) : Prop where
  body : ∀ i, i < count →
    st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 i)) ≠ 0
  terminal : st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 count)) = 0

private theorem scan_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1) = (base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1) = BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i) = _
  rw [BitVec.add_assoc]

/-- A represented symbol supplies the first-NUL scan input, provided the
actual scanning segment and destination select that represented name. -/
theorem symbol_name_nul_scan {st : State} {offset : Nat} {name : List Byte}
    (rep : SymbolName st offset name) (destination : st.regs .di = BitVec.ofNat 16 offset)
    (segment : st.segments .es = st.segments .ds) : NulScanBytes st name.length := by
  constructor
  · intro i inside
    simp only [destination,segment,BitVec.ofNat_add_ofNat]
    rw [rep.bytes i inside]
    exact rep.nonzero name[i] (List.getElem_mem inside)
  · simpa only [destination,segment,BitVec.ofNat_add_ofNat] using rep.terminator

structure InternScanLoopPost (before out : State) (count : Nat) : Prop where
  entry : out.ip = 217
  destination : out.regs .di = before.regs .di+BitVec.ofNat 16 (count+1)
  zero : out.flags.zero = true
  registers : ∀ reg, reg ≠ .di → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem scan_bytes_tail {before next : State} {count : Nat}
    (bytes : NulScanBytes before (count+1)) (post : InternScanStepPost before next) :
    NulScanBytes next count := by
  constructor
  · intro i inside
    rw [post.memory,post.segments,post.destination,← scan_word_succ]
    exact bytes.body (i+1) (by omega)
  · rw [post.memory,post.segments,post.destination,← scan_word_succ]
    exact bytes.terminal

private theorem scan_loop_compose {before next out : State} {count : Nat}
    (first : InternScanStepPost before next) (tail : InternScanLoopPost next out count) :
    InternScanLoopPost before out (count+1) := by
  refine ⟨tail.entry,?_,tail.zero,?_,tail.memory.trans first.memory,
    tail.segments.trans first.segments,tail.direction.trans first.direction,
    tail.interrupt.trans first.interrupt,tail.trap.trans first.trap⟩
  · rw [tail.destination,first.destination,← scan_word_succ]
  · intro reg apart
    exact (tail.registers reg apart).trans (first.registers reg apart)

private theorem scan_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem scan_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

/-- The actual SCASB214/JNE215 loop terminates at the first represented NUL
in exactly two instructions per byte, including the terminator. All admitted
traces retain memory, caller registers and an unchanged BIOS world. This is
the scan subroutine loop, not full Intern search or READ correctness. -/
theorem intern_nul_scan_execution (count : Nat) (st : State)
    (bytes : NulScanBytes st count) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 214) (forward : st.flags.direction = false)
    (zero : readByteReg st .al = 0) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps (2*(count+1)) st out ∧
      BiosExecution (2*(count+1)) st out world world [] ∧ InternScanLoopPost st out count ∧
      (∀ actual, ArchitectureCore.Steps (2*(count+1)) st actual →
        BiosExecution (2*(count+1)) st actual world world [] ∧ InternScanLoopPost st actual count) := by
  induction count generalizing st with
  | zero =>
    have terminal : st.memory (physical (st.segments .es) (st.regs .di)) = 0 := by
      simpa using bytes.terminal
    obtain ⟨run,bios,post,all⟩ := intern_scan_step_execution loaded entry forward zero world
    have finish : ∀ actual, InternScanStepPost st actual → InternScanLoopPost st actual 0 := by
      intro actual result
      refine ⟨?_,?_,result.zero.mpr terminal,result.registers,result.memory,result.segments,
        result.direction,result.interrupt,result.trap⟩
      · simpa [terminal] using result.entry
      · exact result.destination
    refine ⟨internScan2 st,run,bios,finish _ post,?_⟩
    intro actual observed
    obtain ⟨events,result⟩ := all actual observed
    exact ⟨events,finish _ result⟩
  | succ count ih =>
    have nonzero : st.memory (physical (st.segments .es) (st.regs .di)) ≠ BitVec.ofNat 8 0 := by
      simpa using bytes.body 0 (by omega)
    have continueScan : ∀ next, InternScanStepPost st next →
        ∃ out, ArchitectureCore.Steps (2*(count+1)) next out ∧
          BiosExecution (2*(count+1)) next out world world [] ∧ InternScanLoopPost next out count ∧
          (∀ actual, ArchitectureCore.Steps (2*(count+1)) next actual →
            BiosExecution (2*(count+1)) next actual world world [] ∧ InternScanLoopPost next actual count) := by
      intro next post
      have nextCode : RuntimeCodeLoaded next := by
        unfold RuntimeCodeLoaded
        rw [post.memory,post.segments]
        exact loaded
      have nextEntry : next.ip = 214 := by simpa [nonzero] using post.entry
      have nextZero : readByteReg next .al = 0 := by
        unfold readByteReg
        simp only [byteRegWord]
        rw [post.registers .ax (by decide)]
        exact zero
      exact ih next (scan_bytes_tail bytes post) nextCode nextEntry (post.direction.trans forward) nextZero
    obtain ⟨first,firstBios,firstPost,firstAll⟩ := intern_scan_step_execution loaded entry forward zero world
    obtain ⟨out,tail,tailBios,tailPost,tailAll⟩ := continueScan (internScan2 st) firstPost
    have cost : 2*(count+1+1) = 2+2*(count+1) := by omega
    refine ⟨out,?_,?_,scan_loop_compose firstPost tailPost,?_⟩
    · rw [cost]
      exact scan_append first tail
    · rw [cost]
      simpa using bios_execution_append firstBios tailBios
    · intro actual observed
      rw [cost] at observed
      obtain ⟨next,headRun,restRun⟩ := scan_split observed
      obtain ⟨headBios,headPost⟩ := firstAll next headRun
      obtain ⟨ignored,existsRun,existsBios,existsPost,restAll⟩ := continueScan next headPost
      obtain ⟨restBios,restPost⟩ := restAll actual restRun
      constructor
      · rw [cost]
        simpa using bios_execution_append headBios restBios
      · exact scan_loop_compose headPost restPost

end SectorLisp.X86

#print axioms SectorLisp.X86.symbol_name_nul_scan
#print axioms SectorLisp.X86.intern_nul_scan_execution
