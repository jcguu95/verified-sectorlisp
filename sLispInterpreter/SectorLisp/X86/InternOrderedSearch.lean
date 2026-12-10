import SectorLisp.X86.InternSearchFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem ordered_search_split {n m : Nat} {st out : State}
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
private theorem ordered_search_input {base current : State} {scratch : Nat} {token : List Byte}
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

/-- Finite first-match search of the actual contiguous NUL-delimited table.
The induction chooses each first-difference cursor once from original RAM,
before quantifying over allowed loop states, yielding one common total count.
Every admitted trace reaches the first matching offset and actual original
caller, with unchanged memory and BIOS world. Duplicate spellings are allowed.
The theorem uses real candidate instructions; no Intern output or recursive
machine correctness premise is an input. Missing names/new-name copy, initial
entry/heap-frontier restoration and general READ remain separate obligations. -/
theorem intern_ordered_search_uniform {base : State} {scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (found : firstInitialName token records = some result)
    (saved : loadWord base .ss (base.regs .sp) = BitVec.ofNat 16 scratch)
    (count : base.regs .bp = BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1 < 65536)
    (es : base.segments .es = base.segments .ds) (forward : base.flags.direction = false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh = 0) (world : BiosWorld) :
    ∃ steps : Nat, ∀ current : State, InternSearchFrame base current → current.ip = 197 →
      current.regs .di = BitVec.ofNat 16 start →
      ∃ out : State, ArchitectureCore.Steps steps current out ∧ BiosExecution steps current out world world [] ∧
        InternCandidateMatchedPost base out scratch result ∧
        (∀ actual, ArchitectureCore.Steps steps current actual → BiosExecution steps current actual world world [] ∧
          InternCandidateMatchedPost base actual scratch result) := by
  revert scan found
  induction records generalizing start with
  | nil =>
    intro scan found
    simp [firstInitialName] at found
  | cons head rest ih =>
    intro scan found
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish = true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      subst name
      refine ⟨10,?_⟩
      intro current frame entry destination
      have input := ordered_search_input frame saved count es forward zero
      obtain ⟨out,run,bios,post,allActual⟩ := intern_candidate_matched_execution
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2
        input.1 (by rw [parsed.1]; exact destination) input.2.1 input.2.2.1 input.2.2.2.1
        (intern_search_code code frame) entry input.2.2.2.2 world
      have fullPost := intern_search_matched_post frame post
      refine ⟨out,run,bios,?_,?_⟩
      · simpa only [chosen] using fullPost
      · intro actual observed
        obtain ⟨actualBios,actualPost⟩ := allActual actual observed
        exact ⟨actualBios,by simpa only [chosen] using intern_search_matched_post frame actualPost⟩
    · have later : firstInitialName token rest = some result := by
        simpa only [firstInitialName,if_neg equal] using found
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
      have input := ordered_search_input frame saved count es forward zero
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
        obtain ⟨actualNext,observedReject,observedTail⟩ := ordered_search_split (n := rejectedSteps) (m := tailSteps) observed
        obtain ⟨actualRejectBios,actualRejectPost⟩ := allReject actualNext observedReject
        have actualFrame := intern_search_skip_frame frame actualRejectPost
        have actualDestination : actualNext.regs .di = BitVec.ofNat 16 (start+name.length+1) := by
          simpa only [parsed.1] using actualRejectPost.destination
        obtain ⟨_,_,_,_,allActualTail⟩ := tailMachine actualNext actualFrame actualRejectPost.entry actualDestination
        obtain ⟨actualTailBios,actualPost⟩ := allActualTail actual observedTail
        exact ⟨by simpa only [List.nil_append] using bios_execution_append actualRejectBios actualTailBios,actualPost⟩

/-- Instantiate the strengthened search induction at the actual initial
loop197 state. Existence and every admitted trace share the derived count. -/
theorem intern_ordered_search_execution {st : State} {scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep st scratch token) (scan : SymbolScanRep st start records finish)
    (found : firstInitialName token records = some result)
    (saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch)
    (count : st.regs .bp = BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1 < 65536)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 197) (destination : st.regs .di = BitVec.ofNat 16 start)
    (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ (steps : Nat) (out : State), ArchitectureCore.Steps steps st out ∧ BiosExecution steps st out world world [] ∧
      InternCandidateMatchedPost st out scratch result ∧
      (∀ actual, ArchitectureCore.Steps steps st actual → BiosExecution steps st actual world world [] ∧
        InternCandidateMatchedPost st actual scratch result) := by
  obtain ⟨steps,machine⟩ := intern_ordered_search_uniform tokenRep scan found saved count countBound es forward code zero world
  obtain ⟨out,run,bios,post,allActual⟩ := machine st (intern_search_frame_refl st) entry destination
  exact ⟨steps,out,run,bios,post,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_ordered_search_uniform
#print axioms SectorLisp.X86.intern_ordered_search_execution
