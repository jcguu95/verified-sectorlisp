import SectorLisp.X86.InternSearchFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem missing_search_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

/-- Uniform input facts for every actual loop197 state sharing the original
search memory/nonvolatile words. AX/CX/SI/DI/status flags need not agree. -/
private theorem missing_search_input {base current : State} {scratch : Nat} {token : List Byte}
    (frame : InternSearchFrame base current)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (zero : readByteReg base .bh = 0) :
    loadWord current .ss (current.regs .sp) = BitVec.ofNat 16 scratch ∧
      current.regs .bp = BitVec.ofNat 16 (token.length+1) ∧
      current.segments .es = current.segments .ds ∧ current.flags.direction = false ∧ readByteReg current .bh = 0 := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(frame.registers .bp (by decide) (by decide) (by decide) (by decide)).trans count,
    ?_,frame.direction.trans forward,?_⟩
  · simpa [loadWord,stack,frame.memory,frame.segments] using saved
  · rw [frame.segments]
    exact es
  · unfold readByteReg
    simp only [byteRegWord]
    rw [frame.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact zero

structure InternMissingCopyEntryPost (base out : State) (scratch finish : Nat) (token : List Byte) : Prop where
  frame : InternSearchFrame base out
  entry : out.ip = 219
  source : out.regs .si = BitVec.ofNat 16 scratch
  destination : out.regs .di = BitVec.ofNat 16 finish
  candidate : out.regs .ax = BitVec.ofNat 16 finish
  counter : out.regs .cx = BitVec.ofNat 16 (token.length+1)
  saved : loadWord out .ss (out.regs .sp) = BitVec.ofNat 16 scratch

private theorem missing_terminal_execution {base : State} {scratch finish : Nat} {token : List Byte}
    (empty : base.memory (physical (base.segments .ds) (BitVec.ofNat 16 finish)) = 0)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh = 0) (world : BiosWorld)
    (current : State) (frame : InternSearchFrame base current) (entry : current.ip = 197)
    (destination : current.regs .di = BitVec.ofNat 16 finish) :
    ∃ out : State, ArchitectureCore.Steps 6 current out ∧ BiosExecution 6 current out world world [] ∧
      InternMissingCopyEntryPost base out scratch finish token ∧
      (∀ actual, ArchitectureCore.Steps 6 current actual → BiosExecution 6 current actual world world [] ∧
        InternMissingCopyEntryPost base actual scratch finish token) := by
  have input := missing_search_input frame saved count es forward zero
  have actualEmpty : current.memory (physical (current.segments .ds) (current.regs .di)) = 0 := by
    rw [destination,frame.memory,frame.segments]
    exact empty
  have compose : ∀ out : State, InternCandidatePreludePost current out →
      InternMissingCopyEntryPost base out scratch finish token := by
    intro out post
    have fullFrame : InternSearchFrame base out :=
      ⟨post.memory.trans frame.memory,post.segments.trans frame.segments,
        fun reg notDi notAx notSi notCx => (post.registers reg notSi notCx notAx).trans
          (frame.registers reg notDi notAx notSi notCx),
        post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,post.trap.trans frame.trap⟩
    refine ⟨fullFrame,?_,post.source.trans input.1,
      (post.registers .di (by decide) (by decide) (by decide)).trans destination,
      post.candidate.trans destination,post.counter.trans input.2.1,?_⟩
    · rw [post.entry]
      simp only [if_pos actualEmpty]
    · simpa [loadWord,post.memory,post.segments,post.stack] using input.1
  obtain ⟨out,run,bios,post,allActual⟩ := intern_candidate_prelude_execution (intern_search_code code frame)
    entry input.2.2.2.2 world
  exact ⟨out,run,bios,compose out post,fun actual observed =>
    ⟨(allActual actual observed).1,compose actual (allActual actual observed).2⟩⟩

/-- Finite actual search for an absent name reaches empty-record copy entry219.
Each mismatch cursor is derived once from original RAM before all admitted loop
states, so every trace shares a derived total count. The real empty terminal
byte supplies the JE condition; no desired copy-entry state or machine IH is
assumed. New-name REP/POPCX/RET and initial entry are separate compositions. -/
theorem intern_missing_search_uniform {base : State} {scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (missing : firstInitialName token records = none)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1 < 65536)
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh = 0) (world : BiosWorld) :
    ∃ steps : Nat, ∀ current : State, InternSearchFrame base current → current.ip = 197 →
      current.regs .di = BitVec.ofNat 16 start →
      ∃ out : State, ArchitectureCore.Steps steps current out ∧ BiosExecution steps current out world world [] ∧
        InternMissingCopyEntryPost base out scratch finish token ∧
        (∀ actual, ArchitectureCore.Steps steps current actual → BiosExecution steps current actual world world [] ∧
          InternMissingCopyEntryPost base actual scratch finish token) := by
  revert scan missing
  induction records generalizing start with
  | nil =>
    intro scan missing
    have same : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
    subst start
    exact ⟨6,missing_terminal_execution scan.terminal saved count es forward code zero world⟩
  | cons head rest ih =>
    intro scan missing
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish = true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest = none := by
        simpa only [firstInitialName,if_neg equal] using missing
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      obtain ⟨tailSteps,tailMachine⟩ := ih tailScan later
      let byteInput := setReg (setReg base .si (BitVec.ofNat 16 scratch)) .di (BitVec.ofNat 16 offset)
      have source : byteInput.regs .si = BitVec.ofNat 16 scratch := by simp [byteInput,setReg]
      have destination : byteInput.regs .di = BitVec.ofNat 16 offset := by simp [byteInput,setReg]
      have inputEs : byteInput.segments .es = byteInput.segments .ds := es
      have inputToken : ScratchTokenRep byteInput scratch token :=
        ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
      have inputName : SymbolName byteInput offset name :=
        ⟨represented.1.bound,represented.1.nonzero,represented.1.bytes,represented.1.terminator⟩
      obtain ⟨matchedBytes,inside,cursorBound,matching,different⟩ := intern_token_first_mismatch
        (st := byteInput) inputToken inputName source destination inputEs (Ne.symm equal)
      have prefixBytes : ∀ i, i < matchedBytes →
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+i))) =
            base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+i))) := by
        intro i bounded
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using matching i bounded
      have differentBytes : base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (scratch+matchedBytes))) ≠
          base.memory (physical (base.segments .ds) (BitVec.ofNat 16 (offset+matchedBytes))) := by
        simpa [source,destination,inputEs,BitVec.ofNat_add_ofNat,byteInput,setReg,es] using different
      let rejectedSteps := 11+2*(name.length-matchedBytes+1)
      refine ⟨rejectedSteps+tailSteps,?_⟩
      intro current frame entry currentDestination
      have input := missing_search_input frame saved count es forward zero
      obtain ⟨next,rejectRun,rejectBios,rejectPost,allReject⟩ := intern_candidate_rejected_fixed_execution
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2 inside cursorBound
        (by intro i bounded; simpa only [frame.memory,frame.segments] using prefixBytes i bounded)
        (by simpa only [frame.memory,frame.segments] using differentBytes)
        input.1 (by rw [parsed.1]; exact currentDestination) input.2.1 countBound input.2.2.1 input.2.2.2.1
        (intern_search_code code frame) entry input.2.2.2.2 world
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di = BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨out,tailRun,tailBios,post,allTail⟩ := tailMachine next nextFrame rejectPost.entry nextDestination
      have joinedBios := bios_execution_append rejectBios tailBios
      refine ⟨out,?_,?_,post,?_⟩
      · exact bios_execution_steps (by simpa only [List.nil_append] using joinedBios)
      · simpa only [List.nil_append] using joinedBios
      · intro actual observed
        obtain ⟨actualNext,observedReject,observedTail⟩ := missing_search_split (n := rejectedSteps) (m := tailSteps) observed
        obtain ⟨actualRejectBios,actualRejectPost⟩ := allReject actualNext observedReject
        have actualFrame := intern_search_skip_frame frame actualRejectPost
        have actualDestination : actualNext.regs .di = BitVec.ofNat 16 (start+name.length+1) := by
          simpa only [parsed.1] using actualRejectPost.destination
        obtain ⟨_,_,_,_,allActualTail⟩ := tailMachine actualNext actualFrame actualRejectPost.entry actualDestination
        obtain ⟨actualTailBios,actualPost⟩ := allActualTail actual observedTail
        exact ⟨by simpa only [List.nil_append] using bios_execution_append actualRejectBios actualTailBios,actualPost⟩

/-- Actual absent-name search from loop197, with existence and a common
count/full copy-entry frame for every admitted architectural trace. -/
theorem intern_missing_search_execution {st : State} {scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep st scratch token) (scan : SymbolScanRep st start records finish)
    (missing : firstInitialName token records = none)
    (saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch)
    (count : st.regs .bp = BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1 < 65536)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 197) (destination : st.regs .di = BitVec.ofNat 16 start)
    (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ (steps : Nat) (out : State), ArchitectureCore.Steps steps st out ∧ BiosExecution steps st out world world [] ∧
      InternMissingCopyEntryPost st out scratch finish token ∧
      (∀ actual, ArchitectureCore.Steps steps st actual → BiosExecution steps st actual world world [] ∧
        InternMissingCopyEntryPost st actual scratch finish token) := by
  obtain ⟨steps,machine⟩ := intern_missing_search_uniform tokenRep scan missing saved count countBound es forward code zero world
  obtain ⟨out,run,bios,post,allActual⟩ := machine st (intern_search_frame_refl st) entry destination
  exact ⟨steps,out,run,bios,post,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_missing_search_uniform
#print axioms SectorLisp.X86.intern_missing_search_execution
