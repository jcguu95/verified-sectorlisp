import SectorLisp.X86.InternCandidateReload

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

inductive InternCandidateTailSite where
  | count | candidate | compare | branch
  deriving DecidableEq, Repr

def internCandidateTailOffset : InternCandidateTailSite → Nat
  | .count => 199 | .candidate => 201 | .compare => 203 | .branch => 205

def internCandidateTailInstruction : InternCandidateTailSite → RuntimeCore.Instruction
  | .count => .base (.base (.core (.mov (.reg .cx) (.reg .bp))))
  | .candidate => .base (.base (.core (.mov (.reg .ax) (.reg .di))))
  | .compare => .aluByte .cmp (.memory ⟨some .di,none,0,.ds⟩) (.location (.reg .bh))
  | .branch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 12))))

private theorem candidate_tail_certificate (site : InternCandidateTailSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (internCandidateTailOffset site+i)) ++ suffix) =
      some (internCandidateTailInstruction site,2) := by
  cases site <;> cases suffix <;> rfl

private theorem candidate_tail_site_step {st : State} (loaded : RuntimeCodeLoaded st)
    (site : InternCandidateTailSite) (entry : st.ip = BitVec.ofNat 16 (internCandidateTailOffset site))
    (auxiliary : Bool) : RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute false (internCandidateTailInstruction site) 2 st) := by
  have recognized : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (internCandidateTailInstruction site) 2 st) := by
    apply RuntimeCore.runtime_step_window loaded (internCandidateTailOffset site) 2 entry
      (by decide) (by cases site <;> decide)
    exact candidate_tail_certificate site
  have fixed : RuntimeCore.execute auxiliary (internCandidateTailInstruction site) 2 st =
      RuntimeCore.execute false (internCandidateTailInstruction site) 2 st := by cases site <;> rfl
  exact (recognized auxiliary).trans (congrArg some fixed)

private theorem candidate_tail_site_cases {st out : State} (loaded : RuntimeCodeLoaded st)
    (site : InternCandidateTailSite) (entry : st.ip = BitVec.ofNat 16 (internCandidateTailOffset site))
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (internCandidateTailInstruction site) 2 st := by
  have consumed := fetch_runtime_prefix loaded (internCandidateTailOffset site) 2 entry
    (by decide) (by cases site <;> decide)
  have window := candidate_tail_certificate site ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact Option.some.inj (transition.symm.trans (candidate_tail_site_step loaded site entry auxiliary))

def internCandidateTail1 (st : State) := RuntimeCore.execute false (internCandidateTailInstruction .count) 2 st
def internCandidateTail2 (st : State) := RuntimeCore.execute false (internCandidateTailInstruction .candidate) 2 (internCandidateTail1 st)
def internCandidateTail3 (st : State) := RuntimeCore.execute false (internCandidateTailInstruction .compare) 2 (internCandidateTail2 st)
def internCandidateTail4 (st : State) := RuntimeCore.execute false (internCandidateTailInstruction .branch) 2 (internCandidateTail3 st)

private theorem candidate_branch_frame (st : State) :
    let out := execute (.branch .equal (BitVec.ofNat 16 12)) 2 st
    out.memory = st.memory ∧ out.segments = st.segments ∧ out.regs = st.regs ∧ out.flags = st.flags := by
  by_cases taken : conditionHolds st.flags .equal = true
  · simp [execute,setIp,taken]
  · simp [execute,setIp,taken]

private theorem candidate_branch_ip (st : State) :
    (execute (.branch .equal (BitVec.ofNat 16 12)) 2 st).ip =
      if st.flags.zero then st.ip+2+12 else st.ip+2 := by
  cases flag : st.flags.zero <;> simp [execute,conditionHolds,setIp,flag]

private theorem candidate_tail_zero {st : State} (zero : readByteReg st .bh = 0) :
    (internCandidateTail3 st).flags.zero = true ↔ st.memory (physical (st.segments .ds) (st.regs .di)) = 0 := by
  have flag : (internCandidateTail3 st).flags.zero =
      ((st.memory (physical (st.segments .ds) (st.regs .di))-readByteReg st .bh) == 0) := by
    simp [internCandidateTail1,internCandidateTail2,internCandidateTail3,internCandidateTailInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      readOperand,writeOperand,effectiveOffset,byteLocationAluData,readByteLocation,
      RuntimeCore.readByteSource,readByteReg,byteRegWord,byteRegHigh,byteAluFlags,byteAluResult,
      setReg,setFlags,setIp]
  rw [flag,zero]
  simp [beq_iff_eq]

structure InternCandidateTailPost (before out : State) : Prop where
  entry : out.ip = if before.memory (physical (before.segments .ds) (before.regs .di)) = 0 then 219 else 207
  counter : out.regs .cx = before.regs .bp
  candidate : out.regs .ax = before.regs .di
  registers : ∀ reg, reg ≠ .cx → reg ≠ .ax → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- The real MOV CX,BP199 / MOV AX,DI201 / CMP [DI],BH203 / JE205
derive comparison207 versus new-name copy219 from the byte actually read.
No desired match flag, selected branch or machine output is a premise. -/
theorem intern_candidate_tail_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 199) (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ out, ArchitectureCore.Steps 4 st out ∧ BiosExecution 4 st out world world [] ∧
      InternCandidateTailPost st out ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual →
        BiosExecution 4 st actual world world [] ∧ InternCandidateTailPost st actual) := by
  have firstIp : (internCandidateTail1 st).ip = 201 := by change st.ip+2=201; rw [entry]; rfl
  have secondIp : (internCandidateTail2 st).ip = 203 := by change (internCandidateTail1 st).ip+2=203; rw [firstIp]; rfl
  have thirdIp : (internCandidateTail3 st).ip = 205 := by change (internCandidateTail2 st).ip+2=205; rw [secondIp]; rfl
  have firstCode : RuntimeCodeLoaded (internCandidateTail1 st) := loaded
  have secondCode : RuntimeCodeLoaded (internCandidateTail2 st) := loaded
  have thirdCode : RuntimeCodeLoaded (internCandidateTail3 st) := loaded
  have branch := candidate_branch_frame (internCandidateTail3 st)
  have target : (internCandidateTail4 st).ip =
      if st.memory (physical (st.segments .ds) (st.regs .di)) = 0 then 219 else 207 := by
    change (execute (.branch .equal (BitVec.ofNat 16 12)) 2 (internCandidateTail3 st)).ip = _
    rw [candidate_branch_ip,thirdIp]
    by_cases nul : st.memory (physical (st.segments .ds) (st.regs .di)) = BitVec.ofNat 8 0
    · have flag := (candidate_tail_zero zero).mpr nul
      simp [flag,nul]
    · have flag : (internCandidateTail3 st).flags.zero = false := by
        cases actual : (internCandidateTail3 st).flags.zero with
        | false => rfl
        | true => exact False.elim (nul ((candidate_tail_zero zero).mp actual))
      simp [flag,nul]
  have post : InternCandidateTailPost st (internCandidateTail4 st) := by
    refine ⟨target,?_,?_,?_,branch.1,branch.2.1,?_,?_,?_⟩
    · change (execute (.branch .equal (BitVec.ofNat 16 12)) 2 (internCandidateTail3 st)).regs .cx = st.regs .bp
      rw [congrFun branch.2.2.1 .cx]
      rfl
    · change (execute (.branch .equal (BitVec.ofNat 16 12)) 2 (internCandidateTail3 st)).regs .ax = st.regs .di
      rw [congrFun branch.2.2.1 .ax]
      rfl
    · intro reg notCx notAx
      change (execute (.branch .equal (BitVec.ofNat 16 12)) 2 (internCandidateTail3 st)).regs reg = st.regs reg
      rw [congrFun branch.2.2.1 reg]
      simp [internCandidateTail1,internCandidateTail2,internCandidateTail3,internCandidateTailInstruction,
        RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
        readOperand,writeOperand,byteLocationAluData,setReg,setFlags,setIp,notCx,notAx]
    · exact congrArg (fun flags => flags.direction) branch.2.2.2
    · exact congrArg (fun flags => flags.interrupt) branch.2.2.2
    · exact congrArg (fun flags => flags.trap) branch.2.2.2
  have trace : RuntimeCore.Steps 4 st (internCandidateTail4 st) :=
    .succ ⟨false,candidate_tail_site_step loaded .count entry false⟩
      (.succ ⟨false,candidate_tail_site_step firstCode .candidate firstIp false⟩
        (.succ ⟨false,candidate_tail_site_step secondCode .compare secondIp false⟩
          (.succ ⟨false,candidate_tail_site_step thirdCode .branch thirdIp false⟩ (.zero _))))
  refine ⟨internCandidateTail4 st,ArchitectureCore.base_steps_lift trace,
    bios_execution_base_steps trace world,post,?_⟩
  intro actual observed
  have same : actual = internCandidateTail4 st := by
    cases observed with
    | succ first tail =>
      have firstEqual := candidate_tail_site_cases loaded .count entry first
      cases firstEqual
      cases tail with
      | succ second rest =>
        have secondEqual := candidate_tail_site_cases firstCode .candidate firstIp second
        cases secondEqual
        cases rest with
        | succ third last =>
          have thirdEqual := candidate_tail_site_cases secondCode .compare secondIp third
          cases thirdEqual
          cases last with
          | succ fourth final =>
            have fourthEqual := candidate_tail_site_cases thirdCode .branch thirdIp fourth
            cases final
            exact fourthEqual
  rw [same]
  exact ⟨bios_execution_base_steps trace world,post⟩

private theorem candidate_prelude_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem candidate_prelude_split {n m : Nat} {before out : State}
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

structure InternCandidatePreludePost (before out : State) : Prop where
  entry : out.ip = if before.memory (physical (before.segments .ds) (before.regs .di)) = 0 then 219 else 207
  source : out.regs .si = loadWord before .ss (before.regs .sp)
  counter : out.regs .cx = before.regs .bp
  candidate : out.regs .ax = before.regs .di
  stack : out.regs .sp = before.regs .sp
  registers : ∀ reg, reg ≠ .si → reg ≠ .cx → reg ≠ .ax → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- The complete six real candidate-setup instructions from197 derive
SI=savedtoken, CX=BP count, AX=candidate DI, restored SP/memory, and the branch
selected by the candidate's actual first byte. Every admitted trace has this
post and no BIOS events. Comparing/copying, first-match order and whole Intern
return are separate proof obligations; none is assumed as a setup result. -/
theorem intern_candidate_prelude_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 197) (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ out, ArchitectureCore.Steps 6 st out ∧ BiosExecution 6 st out world world [] ∧
      InternCandidatePreludePost st out ∧
      (∀ actual, ArchitectureCore.Steps 6 st actual →
        BiosExecution 6 st actual world world [] ∧ InternCandidatePreludePost st actual) := by
  have compose : ∀ restored out, InternCandidateReloadPost st restored → InternCandidateTailPost restored out →
      InternCandidatePreludePost st out := by
    intro restored out reload tail
    refine ⟨?_,(tail.registers .si (by decide) (by decide)).trans reload.source,?_,?_,
      (tail.registers .sp (by decide) (by decide)).trans reload.stack,?_,tail.memory.trans reload.memory,
      tail.segments.trans reload.segments,?_,?_,?_⟩
    · simpa [reload.memory,reload.segments,reload.registers .di (by decide)] using tail.entry
    · exact tail.counter.trans (reload.registers .bp (by decide))
    · exact tail.candidate.trans (reload.registers .di (by decide))
    · intro reg notSi notCx notAx
      exact (tail.registers reg notCx notAx).trans (reload.registers reg notSi)
    · exact tail.direction.trans (congrArg (fun flags => flags.direction) reload.flags)
    · exact tail.interrupt.trans (congrArg (fun flags => flags.interrupt) reload.flags)
    · exact tail.trap.trans (congrArg (fun flags => flags.trap) reload.flags)
  have tailInput : ∀ restored, InternCandidateReloadPost st restored → readByteReg restored .bh = 0 := by
    intro restored reload
    unfold readByteReg
    simp only [byteRegWord]
    rw [reload.registers .bx (by decide)]
    exact zero
  obtain ⟨restored,reloadRun,reloadBios,reloadCode,reloadPost,reloadAll⟩ :=
    intern_candidate_reload_execution loaded entry world
  obtain ⟨out,tailRun,tailBios,tailPost,tailAll⟩ :=
    intern_candidate_tail_execution reloadCode reloadPost.entry (tailInput restored reloadPost) world
  refine ⟨out,candidate_prelude_append reloadRun tailRun,?_,compose restored out reloadPost tailPost,?_⟩
  · simpa using bios_execution_append reloadBios tailBios
  · intro actual observed
    obtain ⟨actualRestored,observedReload,observedTail⟩ := candidate_prelude_split (n := 2) (m := 4) observed
    obtain ⟨actualReloadBios,actualReloadCode,actualReloadPost⟩ := reloadAll actualRestored observedReload
    obtain ⟨_,_,_,_,actualTailAll⟩ := intern_candidate_tail_execution actualReloadCode actualReloadPost.entry
      (tailInput actualRestored actualReloadPost) world
    obtain ⟨actualTailBios,actualTailPost⟩ := actualTailAll actual observedTail
    exact ⟨by simpa using bios_execution_append actualReloadBios actualTailBios,
      compose actualRestored actual actualReloadPost actualTailPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_candidate_tail_execution
#print axioms SectorLisp.X86.intern_candidate_prelude_execution
