import SectorLisp.X86.AdmittedInternCurrentKernelCheck
import SectorLisp.X86.GetObjectAtomSpareExecution
import SectorLisp.X86.GetObjectCallerDispatch
import SectorLisp.X86.InternReaderSpareExecution
import SectorLisp.X86.InternReaderSpareBytes
import SectorLisp.X86.GetObjectTokenAtomBridge
import SectorLisp.X86.InternFoundProcedure
import SectorLisp.X86.InternProcedure
import SectorLisp.X86.InternNewNameProcedure
import SectorLisp.X86.InternMissingSearch
import SectorLisp.X86.InternOrderedSearchCallerReturn
import SectorLisp.X86.InternCandidateCompareResources
import SectorLisp.X86.InternCandidate
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.InternEntryCallerPrefix
import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternSites
import SectorLisp.X86.InternCopyReturn
import SectorLisp.X86.InternCompareCallerHead
import SectorLisp.X86.InternScanLoop
import SectorLisp.X86.InternCandidateSkip
import SectorLisp.X86.InternMismatchPrelude
import SectorLisp.X86.InternMatchReturn
import SectorLisp.X86.InternScanNextCallerPrefix
import SectorLisp.X86.InternCandidateSkipCallerPrefix



namespace SectorLisp.X86.FirmwareAdmittedInternSetupObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCandidateObservedDraft

theorem admitted_intern_setup_six_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=197)
    (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ middle remaining, count=6+remaining ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        6 before middle world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle out world after events ∧
      RuntimeCodeLoaded middle ∧ InternCandidatePreludePost before middle ∧
      Compatible middle world := by
  obtain ⟨firstCount,firstCost,firstPrefix,firstTail,firstCode,reload,firstCompatible⟩ :=
    admitted_intern_reload_two_parent_suffix transport code entry stack upper initial run
  have nextEntry : (internCandidateReload2 before).ip=199 := by
    change before.ip+1+1=199
    rw [entry]
    rfl
  have nextZero : readByteReg (internCandidateReload2 before) .bh=0 := by
    unfold readByteReg
    simp only [byteRegWord]
    rw [reload.registers .bx (by decide)]
    exact zero
  have nextStack := reload.stack.trans stack
  have nextUpper : ((internCandidateReload2 before).regs .sp).toNat+1<32768 := by
    rw [reload.stack]
    exact upper
  obtain ⟨remaining,secondCost,secondPrefix,tail,loaded,post,compatible⟩ :=
    admitted_intern_candidate_four_parent_suffix transport firstCode nextEntry nextZero nextStack
      nextUpper firstCompatible firstTail
  have wholePost : InternCandidatePreludePost before
      (internCandidateTail4 (internCandidateReload2 before)) := by
    refine ⟨?_,(post.registers .si (by decide) (by decide)).trans reload.source,?_,?_,
      (post.registers .sp (by decide) (by decide)).trans reload.stack,?_,post.memory.trans reload.memory,
      post.segments.trans reload.segments,?_,?_,?_⟩
    · simpa [reload.memory,reload.segments,reload.registers .di (by decide)] using post.entry
    · exact post.counter.trans (reload.registers .bp (by decide))
    · exact post.candidate.trans (reload.registers .di (by decide))
    · intro reg notSi notCx notAx
      exact (post.registers reg notCx notAx).trans (reload.registers reg notSi)
    · exact post.direction.trans (congrArg (fun flags => flags.direction) reload.flags)
    · exact post.interrupt.trans (congrArg (fun flags => flags.interrupt) reload.flags)
    · exact post.trap.trans (congrArg (fun flags => flags.trap) reload.flags)
  refine ⟨_,remaining,by omega,?_,tail,loaded,wholePost,compatible⟩
  simpa only [List.nil_append] using firstPrefix.append_prefix secondPrefix
end SectorLisp.X86.FirmwareAdmittedInternSetupObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternSetupObservedDraft.admitted_intern_setup_six_parent_suffix

namespace SectorLisp.X86.FirmwareAdmittedInternCandidateCasesObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternSetupObservedDraft FirmwareAdmittedInternMatchedSemanticDraft
open FirmwareAdmittedInternSkipSemanticDraft

theorem admitted_intern_candidate_matched_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {original before out : State} {world after : BiosWorld}
    {events : List BiosEvent} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep before scratch name) (candidate : SymbolName before symbol name)
    (nonempty : name≠[])
    (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (counter : before.regs .bp=BitVec.ofNat 16 (name.length+1))
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=197) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+3<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=10 ∧ InternCandidateMatchedPost before out scratch symbol ∧ world=after ∧ events=[] ∧
      RuntimeCodeLoaded out ∧ AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        10 before out world world [] ∧ Compatible out after := by
  have setupUpper : (before.regs .sp).toNat+1<32768 := by omega
  obtain ⟨middle,remaining,cost,actualPrefix,tail,loaded,setup,compatible⟩ :=
    admitted_intern_setup_six_parent_suffix transport code entry zero stack setupUpper initial run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  have middleUpper : (middle.regs .sp).toNat+3<32768 := by rw [setup.stack]; exact upper
  obtain ⟨lastCount,result,worldEq,eventEq,returnedCode,lastPrefix,lastCompatible⟩ :=
    admitted_intern_matching_name_parent_return transport ready.token ready.name ready.source
      ready.destination ready.candidateWord ready.saved ready.segments ready.counter ready.direction
      ready.code ready.entry (setup.stack.trans stack) middleUpper compatible tail
  have post : InternCandidateMatchedPost before out scratch symbol := by
    refine ⟨result.result,result.restored,?_,?_,?_,result.memory.trans setup.memory,
      result.segments.trans setup.segments,result.direction.trans setup.direction,
      result.interrupt.trans setup.interrupt,result.trap.trans setup.trap⟩
    · simpa [loadWord,setup.memory,setup.segments,setup.stack] using result.returned
    · rw [result.stack,setup.stack]
    · intro reg notAx notCx notSp notSi notDi
      exact (result.registers reg notCx notSp notSi notDi).trans (setup.registers reg notSi notCx notAx)
  refine ⟨by omega,post,worldEq,eventEq,returnedCode,?_,lastCompatible⟩
  simpa only [List.nil_append] using actualPrefix.append_prefix lastPrefix

theorem admitted_intern_candidate_rejected_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {original before out : State} {world after : BiosWorld}
    {events : List BiosEvent} {scratch symbol : Nat} {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName) (candidate : SymbolName before symbol candidateName)
    (nonempty : candidateName≠[]) (different : tokenName≠candidateName)
    (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (counter : before.regs .bp=BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (lengthBound : tokenName.length+1<65536)
    (code : RuntimeCodeLoaded before) (entry : before.ip=197) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ matchedBytes next remaining, matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=11+2*(candidateName.length-matchedBytes+1)+remaining ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        (11+2*(candidateName.length-matchedBytes+1)) before next world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining next out world after events ∧
      InternCandidateSkipPost before next (symbol+candidateName.length+1) ∧ Compatible next world := by
  obtain ⟨middle,setupRemaining,setupCost,actualPrefix,tail,loaded,setup,compatible⟩ :=
    admitted_intern_setup_six_parent_suffix transport code entry zero stack upper initial run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by rw [setup.stack]; exact upper
  obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,skipCost,skipPrefix,remainingRun,skipPost,lastCompatible⟩ :=
    admitted_intern_candidate_skip_parent_suffix transport ready.token ready.name ready.source
      ready.destination ready.segments different lengthBound ready.counter ready.direction ready.code ready.entry
      (setup.stack.trans stack) middleUpper compatible tail
  have post : InternCandidateSkipPost before next (symbol+candidateName.length+1) := by
    refine ⟨skipPost.entry,skipPost.destination,skipPost.ax,?_,skipPost.memory.trans setup.memory,
      skipPost.segments.trans setup.segments,skipPost.direction.trans setup.direction,
      skipPost.interrupt.trans setup.interrupt,skipPost.trap.trans setup.trap⟩
    intro reg notDi notAx notSi notCx
    exact (skipPost.registers reg notDi notAx notSi notCx).trans (setup.registers reg notSi notCx notAx)
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,remainingRun,post,lastCompatible⟩
  have total : 11+2*(candidateName.length-matchedBytes+1)=6+(5+2*(candidateName.length-matchedBytes+1)) := by omega
  rw [total]
  simpa only [List.nil_append] using actualPrefix.append_prefix skipPrefix
end SectorLisp.X86.FirmwareAdmittedInternCandidateCasesObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidateCasesObservedDraft.admitted_intern_candidate_matched_parent_return
#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidateCasesObservedDraft.admitted_intern_candidate_rejected_parent_suffix

namespace SectorLisp.X86.FirmwareAdmittedInternOrderedObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCandidateCasesObservedDraft

theorem admitted_intern_ordered_existing_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {base original : State} {scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (found : firstInitialName token records=some result)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2)
    (upper : (base.regs .sp).toNat+3<32768) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      Compatible current world → AdmittedBiosUntil Protected
        (fun st => (original.regs .sp).toNat<(st.regs .sp).toNat) count current out world after events →
      InternCandidateMatchedPost base out scratch result ∧ world=after ∧ events=[] ∧ Compatible out after := by
  revert scan found
  induction records generalizing start with
  | nil =>
    intro scan found
    simp [firstInitialName] at found
  | cons head rest ih =>
    intro scan found
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    intro current out count world after events frame entry destination initial run
    have currentStack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
    have currentUpper : (current.regs .sp).toNat+3<32768 := by rw [currentStack]; exact upper
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      subst name
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨actualCost,post,worldSame,eventSame,loaded,actualPrefix,compatible⟩ :=
        admitted_intern_candidate_matched_parent_return transport
          (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2
          input.saved (by rw [parsed.1]; exact destination) input.counter input.segments input.direction
          (intern_search_code code frame) entry input.zero input.stack currentUpper initial run
      exact ⟨by simpa only [chosen] using intern_search_matched_post frame post,worldSame,eventSame,compatible⟩
    · have later : firstInitialName token rest=some result := by
        simpa only [firstInitialName,if_neg equal] using found
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      have input := intern_search_caller_input frame saved counter es forward zero stack
      have narrowUpper : (current.regs .sp).toNat+1<32768 := by omega
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,actualCost,actualPrefix,tail,rejectPost,compatible⟩ :=
        admitted_intern_candidate_rejected_parent_suffix transport (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack narrowUpper initial run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      exact ih tailScan later nextFrame rejectPost.entry nextDestination compatible tail
end SectorLisp.X86.FirmwareAdmittedInternOrderedObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternOrderedObservedDraft.admitted_intern_ordered_existing_parent_return

namespace SectorLisp.X86.FirmwareAdmittedInternMissingObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternSetupObservedDraft FirmwareAdmittedInternCandidateCasesObservedDraft
theorem admitted_intern_missing_copy_parent_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {base original : State} {scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (missing : firstInitialName token records=none)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2)
    (upper : (base.regs .sp).toNat+1<32768) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      Compatible current world → AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count current out world after events →
      ∃ (prefixCount : Nat) (copyState : State) (remaining : Nat), count=prefixCount+remaining ∧
        AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) prefixCount current copyState world world [] ∧
        AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining copyState out world after events ∧
        InternMissingCopyEntryPost base copyState scratch finish token ∧ Compatible copyState world := by
  revert scan missing
  induction records generalizing start with
  | nil =>
    intro scan missing
    have atFinish : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
    intro current out count world after events frame entry destination initial run
    have input := intern_search_caller_input frame saved counter es forward zero stack
    have currentSp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
    have currentUpper : (current.regs .sp).toNat+1<32768 := by rw [currentSp]; exact upper
    obtain ⟨prepared,remaining,setupCost,setupPrefix,tail,loaded,setup,compatible⟩ :=
      admitted_intern_setup_six_parent_suffix transport (intern_search_code code frame) entry input.zero
        input.stack currentUpper initial run
    have actualEmpty : current.memory (physical (current.segments .ds) (current.regs .di))=0 := by
      rw [destination,atFinish,frame.memory,frame.segments]
      exact scan.terminal
    have preparedEntry : prepared.ip=219 := by simpa [actualEmpty] using setup.entry
    have copyFrame : InternSearchFrame base prepared := by
      refine ⟨setup.memory.trans frame.memory,setup.segments.trans frame.segments,?_,
        setup.direction.trans frame.direction,setup.interrupt.trans frame.interrupt,setup.trap.trans frame.trap⟩
      intro reg notDi notAx notSi notCx
      exact (setup.registers reg notSi notCx notAx).trans (frame.registers reg notDi notAx notSi notCx)
    have preparedSp : prepared.regs .sp=base.regs .sp :=
      copyFrame.registers .sp (by decide) (by decide) (by decide) (by decide)
    have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
      simpa [loadWord,preparedSp,copyFrame.memory,copyFrame.segments] using saved
    have copyPost : InternMissingCopyEntryPost base prepared scratch finish token := by
      refine ⟨copyFrame,preparedEntry,setup.source.trans input.saved,?_,?_,setup.counter.trans input.counter,preparedSaved⟩
      · simpa only [atFinish] using (setup.registers .di (by decide) (by decide) (by decide)).trans destination
      · simpa only [atFinish] using setup.candidate.trans destination
    exact ⟨6,prepared,remaining,by omega,setupPrefix,tail,copyPost,compatible⟩
  | cons head rest ih =>
    intro scan missing
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    intro current out count world after events frame entry destination initial run
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest=none := by
        simpa only [firstInitialName,if_neg equal] using missing
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      have input := intern_search_caller_input frame saved counter es forward zero stack
      have currentSp := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have currentUpper : (current.regs .sp).toNat+1<32768 := by rw [currentSp]; exact upper
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,rejectCost,rejectPrefix,tail,rejectPost,compatible⟩ :=
        admitted_intern_candidate_rejected_parent_suffix transport (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack currentUpper initial run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨tailCount,copyState,rest,tailCost,tailPrefix,copyTail,copyPost,lastCompatible⟩ :=
        ih tailScan later nextFrame rejectPost.entry nextDestination compatible tail
      refine ⟨11+2*(name.length-matchedBytes+1)+tailCount,copyState,rest,by omega,?_,copyTail,copyPost,lastCompatible⟩
      simpa only [List.nil_append] using rejectPrefix.append_prefix tailPrefix

end SectorLisp.X86.FirmwareAdmittedInternMissingObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternMissingObservedDraft.admitted_intern_missing_copy_parent_prefix

namespace SectorLisp.X86.FirmwareAdmittedInternNewNameObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternEntryObservedDraft FirmwareAdmittedInternMissingObservedDraft
open FirmwareAdmittedInternCopyObservedDraft
theorem admitted_intern_new_name_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (missing : firstInitialName token records=none)
    (nonempty : token≠[])
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (sourceEnd : scratch+token.length+1<65536) (destinationEnd : finish+token.length+1<32768)
    (codeSeparate : 471≤finish) (copyTokenSeparate : finish+token.length+1≤scratch)
    (copyStackSeparate : finish+token.length+1<(st.regs .sp).toNat-2)
    (fields : ∀ offset car cdr, semantic.atomicFields offset=some (car,cdr) → offset+3<finish)
    (empty : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    InternNewNameProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] ∧ Compatible out after := by
  obtain ⟨auxiliary,entryRemaining,entryCost,entryPrefix,entryTail,preparedPost,preparedCompatible⟩ :=
    admitted_intern_entry_five_parent_full_post transport rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper
    (by intro offset car cdr defined; have extent := fields offset car cdr defined; omega)
    tokenSeparate (by omega) (Eq.refl _) initial run
  let prepared := internPreparation4 auxiliary (internSave st)
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans forward
  have two : (2 : Word).toNat=2 := by decide
  have preparedUpper : (prepared.regs .sp).toNat+1<32768 := by
    have number : (prepared.regs .sp).toNat=(st.regs .sp).toNat-2 := by
      rw [preparedPost.stack]
      simpa using word_decrement_toNat (st.regs .sp) 2 (by omega)
    omega
  obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry,copyCompatible⟩ :=
    admitted_intern_missing_copy_parent_prefix transport preparedPost.tokenRep preparedPost.scanRep missing preparedPost.saved
      preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack preparedUpper
      (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination preparedCompatible entryTail
  have originalScratch : st.regs .cx=BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [scratchStart,BitVec.toNat_ofNat]
    omega
  have preparedCx : prepared.regs .cx=st.regs .cx := preparedPost.registers .cx (by decide) (by decide) (by decide)
  have preparedScratch : prepared.regs .cx=BitVec.ofNat 16 scratch := preparedCx.trans originalScratch
  have preparedStackNat : (prepared.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [preparedPost.stack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have preparedSs : prepared.segments .ss=0x7c0 := (congrFun preparedPost.segments .ss).trans ss
  have preparedCs : prepared.segments .cs=0x7c0 := (congrFun preparedPost.segments .cs).trans cs
  have preparedEsBoot : prepared.segments .es=0x7c0 := (congrFun preparedPost.segments .es).trans es
  have preparedMemory : prepared.memory=(internSave st).memory := rfl
  have padPoint : (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat=
      31744+finish+token.length+1 := by
    rw [rep.heap.ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have preparedEmpty : prepared.memory (physical (prepared.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))=0 := by
    rw [preparedPost.segments,preparedMemory]
    have savedByte := intern_save_byte_frame ss lower upper
      (p := physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))
      (Or.inl (by rw [padPoint]; omega))
    exact savedByte.trans empty
  have copySp : copyState.regs .sp=prepared.regs .sp :=
    copyEntry.frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  have copySpNat : (copyState.regs .sp).toNat=(st.regs .sp).toNat-2 := by rw [copySp,preparedStackNat]
  have copyStack : copyState.regs .sp=st.regs .sp-2 := copySp.trans preparedPost.stack
  have copyDs : copyState.segments .ds=0x7c0 :=
    (congrFun copyEntry.frame.segments .ds).trans ((congrFun preparedPost.segments .ds).trans rep.heap.ds)
  have copyEs : copyState.segments .es=0x7c0 := (congrFun copyEntry.frame.segments .es).trans preparedEsBoot
  have copySs : copyState.segments .ss=0x7c0 := (congrFun copyEntry.frame.segments .ss).trans preparedSs
  have copyCs : copyState.segments .cs=0x7c0 := (congrFun copyEntry.frame.segments .cs).trans preparedCs
  have copyForward : copyState.flags.direction=false := copyEntry.frame.direction.trans preparedForward
  obtain ⟨copyCount,copyStateEq,worldSame,eventSame,outCode,copyPost,copyPrefix,lastCompatible⟩ :=
    admitted_intern_copy_three_parent_return transport copyEntry.source copyEntry.destination
    copyEntry.counter copyForward copyDs copyEs copySs copyCs sourceEnd destinationEnd codeSeparate
    (by rw [copySpNat]; omega) (by rw [copySpNat]; omega)
    (intern_search_code preparedPost.code copyEntry.frame) copyEntry.entry copyStack copyCompatible copyTail
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_missing_copy_return_execution
    preparedPost.representation preparedPost.tokenRep preparedPost.scanRep missing nonempty preparedScratch copyEntry
    preparedPost.code preparedCs preparedSs preparedEsBoot preparedForward sourceEnd destinationEnd codeSeparate
    copyTokenSeparate (by rw [preparedStackNat]; omega) (by rw [preparedStackNat]; omega) fields preparedEmpty world
  obtain ⟨actualBios,result⟩ := all out (by simpa only [copyCount] using (admitted_until_actual_models copyTail).2)
  have caller : loadWord prepared .ss (st.regs .sp)=loadWord st .ss (st.regs .sp) :=
    preparedPost.callerWords (st.regs .sp) (Nat.le_refl _) upper
  have returned : out.ip=loadWord st .ss (st.regs .sp) := by
    rw [result.returned,preparedPost.stack,intern_saved_stack_pop]
    exact caller
  have outStack : out.regs .sp=st.regs .sp+2 := by
    rw [copyPost.stack,copyStack]
    rw [show (4 : Word)=2+2 from by decide,←BitVec.add_assoc,intern_saved_stack_pop]
  have post : InternNewNameProcedurePost semantic st out scratch finish token records := by
    refine ⟨result.representation,result.code,result.result,result.resultBound,result.restored.trans preparedCx,
      returned,outStack,result.tokenRep,result.scanRep,result.firstMatch,?_,result.segments.trans preparedPost.segments,
      result.direction.trans preparedPost.direction,result.interrupt.trans preparedPost.interrupt,
      result.trap.trans preparedPost.trap,?_⟩
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (result.registers reg notAx notCx notSp notSi notDi).trans (preparedPost.registers reg notSp notBp notDi)
    · intro offset above bounded
      have currentAbove : (prepared.regs .sp).toNat≤offset.toNat := by rw [preparedStackNat]; omega
      exact (result.callerWords offset currentAbove bounded).trans (preparedPost.callerWords offset above bounded)
  exact ⟨post,worldSame,eventSame,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternNewNameObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternNewNameObservedDraft.admitted_intern_new_name_original_parent_return

namespace SectorLisp.X86.FirmwareAdmittedInternFoundFullObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternEntryObservedDraft FirmwareAdmittedInternOrderedObservedDraft
theorem admitted_intern_found_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish symbol : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (found : firstInitialName token records=some symbol)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ offset car cdr, semantic.atomicFields offset=some (car,cdr) → offset+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    InternFoundProcedurePost semantic st out scratch symbol token records finish ∧ world=after ∧ events=[] ∧ Compatible out after := by
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost,preparedCompatible⟩ :=
    admitted_intern_entry_five_parent_full_post transport rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate (Eq.refl _) initial run
  let prepared := internPreparation4 auxiliary (internSave st)
  have scratchWord : st.regs .cx=BitVec.ofNat 16 scratch := by
    apply BitVec.eq_of_toNat_eq
    have bound := (st.regs .cx).isLt
    simp only [scratchStart,BitVec.toNat_ofNat]
    omega
  have preparedScratch : prepared.regs .cx=BitVec.ofNat 16 scratch :=
    (preparedPost.registers .cx (by decide) (by decide) (by decide)).trans scratchWord
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedUpper : (prepared.regs .sp).toNat+3<32768 := by
    have number : (prepared.regs .sp).toNat=(st.regs .sp).toNat-2 := by
      rw [preparedPost.stack]
      simpa using word_decrement_toNat (st.regs .sp) 2 (by omega)
    omega
  obtain ⟨matched,worldSame,eventSame,lastCompatible⟩ :=
    admitted_intern_ordered_existing_parent_return transport preparedPost.tokenRep preparedPost.scanRep
    found preparedPost.saved preparedPost.counter countBound preparedEs (preparedPost.direction.trans forward)
      preparedPost.code preparedZero preparedPost.stack preparedUpper (intern_search_frame_refl prepared)
      preparedPost.entry preparedPost.destination preparedCompatible tail
  have outRep := intern_matched_eval_memory preparedPost.representation preparedScratch matched
  have outCode : RuntimeCodeLoaded out := by
    unfold RuntimeCodeLoaded
    rw [matched.memory,matched.segments]
    exact preparedPost.code
  have outToken : ScratchTokenRep out scratch token := by
    refine ⟨preparedPost.tokenRep.bound,preparedPost.tokenRep.nonzero,?_,?_⟩
    · intro i inside
      rw [matched.memory,matched.segments]
      exact preparedPost.tokenRep.bytes i inside
    · rw [matched.memory,matched.segments]
      exact preparedPost.tokenRep.terminator
  have outScan : SymbolScanRep out 0 records finish := by
    refine ⟨preparedPost.scanRep.chain,?_,?_,preparedPost.scanRep.bounded⟩
    · intro offset name member
      have old := preparedPost.scanRep.names offset name member
      refine ⟨symbolName_frame old.1 ?_,old.2⟩
      intro i inside
      rw [matched.memory,matched.segments]
    · rw [matched.memory,matched.segments]
      exact preparedPost.scanRep.terminal
  have caller : loadWord prepared .ss (st.regs .sp)=loadWord st .ss (st.regs .sp) :=
    preparedPost.callerWords (st.regs .sp) (Nat.le_refl _) upper
  have returned : out.ip=loadWord st .ss (st.regs .sp) := by
    rw [matched.returned,preparedPost.stack,intern_saved_stack_pop]
    exact caller
  have outStack : out.regs .sp=st.regs .sp+2 := by
    rw [matched.stack,preparedPost.stack]
    rw [show (4 : Word)=2+2 from by decide,←BitVec.add_assoc,intern_saved_stack_pop]
  have post : InternFoundProcedurePost semantic st out scratch symbol token records finish := by
    refine ⟨outRep,outCode,matched.result,intern_first_match_bound preparedPost.scanRep found,
      matched.restored.trans scratchWord.symm,returned,outStack,outToken,outScan,?_,
      matched.segments.trans preparedPost.segments,matched.direction.trans preparedPost.direction,
      matched.interrupt.trans preparedPost.interrupt,matched.trap.trans preparedPost.trap,?_⟩
    · intro reg notAx notCx notSp notSi notDi notBp
      exact (matched.registers reg notAx notCx notSp notSi notDi).trans
        (preparedPost.registers reg notSp notBp notDi)
    · intro offset above bounded
      have word : loadWord out .ss offset=loadWord prepared .ss offset := by
        unfold loadWord
        rw [matched.memory,matched.segments]
      exact word.trans (preparedPost.callerWords offset above bounded)
  exact ⟨post,worldSame,eventSame,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternFoundFullObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternFoundFullObservedDraft.admitted_intern_found_original_parent_return

namespace SectorLisp.X86.FirmwareAdmittedInternProcedureFullObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternFoundFullObservedDraft FirmwareAdmittedInternNewNameObservedDraft
theorem admitted_intern_full_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (nonempty : token ≠ [])
    (scratchStart : (st.regs .cx).toNat = scratch) (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536) (code : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (es : st.segments .es = 0x7c0) (forward : st.flags.direction = false)
    (zero : readByteReg st .bh = 0) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) → symbol+3 < (st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length < (st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat ≤ scratch)
    (tableSeparate : finish < (st.regs .sp).toNat-2)
    (appendResources : firstInitialName token records = none → InternAppendResources semantic st scratch finish token)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] ∧ Compatible out after := by
  cases lookup : firstInitialName token records with
  | none =>
    have resources := appendResources lookup
    obtain ⟨result,worldSame,eventSame,compatible⟩ := admitted_intern_new_name_original_parent_return transport rep tokenRep scanRep lookup
      nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper tokenSeparate
      resources.sourceEnd resources.destinationEnd resources.codeSeparate resources.tokenSeparate resources.stackSeparate
      resources.fields resources.empty initial run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_new lookup] using result.resultWord
      · simpa only [intern_name_new lookup] using result.resultBound
      · simpa only [intern_name_new lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame,compatible⟩
  | some symbol =>
    obtain ⟨result,worldSame,eventSame,compatible⟩ := admitted_intern_found_original_parent_return transport rep tokenRep scanRep lookup
      scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow tokenSeparate tableSeparate initial run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_existing lookup] using result.resultWord
      · simpa only [intern_name_existing lookup] using result.resultBound
      · simpa only [intern_name_existing lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternProcedureFullObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternProcedureFullObservedDraft.admitted_intern_full_original_parent_return

namespace SectorLisp.X86.FirmwareAdmittedGetObjectAtomObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternProcedureFullObservedDraft
theorem admitted_get_object_token_atom_original_parent_return {semantic : AssemblyLisp.EvalState}
    {returned middle : State} {pending : Byte} {keys : List BiosKey}
    {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (observed : scanToken pending [] keys=some result) (notOpening : result.token≠[40])
    (es : returned.segments .es=0x7c0) (forward : returned.flags.direction=false)
    (zero : readByteReg returned .bh=0) (cs : returned.segments .cs=0x7c0) (ss : returned.segments .ss=0x7c0)
    (lower : 514≤(returned.regs .sp).toNat) (upper : (returned.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat-2)
    (tableSeparate : finish<(returned.regs .sp).toNat-2)
    (appendResources : firstInitialName result.token records=none →
      InternAppendResources (keyboardEchoState semantic result.cache) returned
        (32768+4*semantic.data.next) finish result.token)
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {out : State} {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible middle world)
    (run : AdmittedBiosUntil Protected
      (fun current => (returned.regs .sp).toNat<(current.regs .sp).toNat)
      count middle out world after events) :
    InternProcedurePost (keyboardEchoState semantic result.cache) returned out
      (32768+4*semantic.data.next) finish result.token records ∧
      world=after ∧ events=[] ∧ Compatible out after := by
  have indices := get_object_token_branch_indices branch upper
  have entry : middle.ip=189 := by
    simpa only [if_neg notOpening] using branch.entry
  have nonempty : result.token≠[] := by
    intro empty
    have length := scan_token_nonempty observed
    rw [empty] at length
    simp at length
  have actualZero : readByteReg middle .bh=0 := by
    simpa only [readByteReg,branch.frame.registers] using zero
  have actualRun : AdmittedBiosUntil Protected
      (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      count middle out world after events := by
    simpa only [branch.frame.registers] using run
  obtain ⟨post,worldEq,eventEq,compatible⟩ :=
    admitted_intern_full_original_parent_return transport branch.representation branch.token branch.symbols nonempty
      indices.1 indices.2.1 indices.2.2.1 branch.code entry
      (by simpa only [branch.frame.segments] using es) (branch.frame.direction.trans forward) actualZero
      (by simpa only [branch.frame.segments] using cs) (by simpa only [branch.frame.segments] using ss)
      (by simpa only [branch.frame.registers] using lower) (by simpa only [branch.frame.registers] using upper)
      (by simpa only [keyboardEchoState,branch.frame.registers] using fields)
      (Or.inr indices.2.2.2) (by simpa only [branch.frame.registers] using tableSeparate)
      (fun missing => get_object_append_resources (appendResources missing) branch.frame) initial actualRun
  exact ⟨get_object_intern_post branch.frame post,worldEq,eventEq,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetObjectAtomObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedGetObjectAtomObservedDraft.admitted_get_object_token_atom_original_parent_return

namespace SectorLisp.X86.FirmwareAdmittedInternReaderSpareObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternProcedureFullObservedDraft FirmwareAdmittedInternEntryObservedDraft
open FirmwareAdmittedInternOrderedObservedDraft FirmwareAdmittedInternMissingObservedDraft
open FirmwareAdmittedInternCopyObservedDraft
theorem admitted_intern_reader_spare_original_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish limit : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (spare : ReaderSpareBytes st finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token records finish).finish≤limit)
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (nonempty : token≠[])
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded st) (entry : st.ip=189)
    (es : st.segments .es=0x7c0) (forward : st.flags.direction=false)
    (zero : readByteReg st .bh=0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (appendResources : firstInitialName token records=none → InternAppendResources semantic st scratch finish token)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] ∧
      ReaderSpareBytes out (internName token records finish).finish limit ∧ Compatible out after := by
  obtain ⟨post,worldSame,eventSame,lastCompatible⟩ := admitted_intern_full_original_parent_return transport rep tokenRep scanRep nonempty
    scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow
    tokenSeparate tableSeparate appendResources initial run
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost,preparedCompatible⟩ :=
    admitted_intern_entry_five_parent_full_post transport rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate (Eq.refl _) initial run
  let prepared := internPreparation4 auxiliary (internSave st)
  have preparedSpare : ReaderSpareBytes prepared finish limit :=
    intern_preparation_spare_bytes spare auxiliary rep.heap.ds cs ss lower upper separate
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans forward
  have preparedNumber : (prepared.regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [preparedPost.stack]
    simpa using word_decrement_toNat (st.regs .sp) 2 (by omega)
  have preparedUpper : (prepared.regs .sp).toNat+3<32768 := by omega
  have preparedNarrow : (prepared.regs .sp).toNat+1<32768 := by omega
  have preserved : ReaderSpareBytes out (internName token records finish).finish limit := by
    cases lookup : firstInitialName token records with
    | some symbol =>
      obtain ⟨matched,ignoredWorld,ignoredEvents,ignoredCompatible⟩ :=
        admitted_intern_ordered_existing_parent_return transport preparedPost.tokenRep
        preparedPost.scanRep lookup preparedPost.saved preparedPost.counter countBound preparedEs preparedForward
        preparedPost.code preparedZero preparedPost.stack preparedUpper (intern_search_frame_refl prepared)
        preparedPost.entry preparedPost.destination preparedCompatible tail
      rw [intern_name_existing lookup]
      refine ⟨preparedSpare.ordered,preparedSpare.bounded,?_⟩
      intro offset above below
      rw [matched.memory,matched.segments]
      exact preparedSpare.bytes offset above below
    | none =>
      have resources := appendResources lookup
      have appendedWithin : finish+token.length+1≤limit := by simpa only [intern_name_new lookup] using within
      obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry,copyCompatible⟩ :=
        admitted_intern_missing_copy_parent_prefix transport preparedPost.tokenRep preparedPost.scanRep lookup preparedPost.saved
          preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack preparedNarrow
          (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination preparedCompatible tail
      have copySp : copyState.regs .sp=prepared.regs .sp :=
        copyEntry.frame.registers .sp (by decide) (by decide) (by decide) (by decide)
      have copyStack : copyState.regs .sp=st.regs .sp-2 := copySp.trans preparedPost.stack
      have copySpNat : (copyState.regs .sp).toNat=(st.regs .sp).toNat-2 := by
        rw [copyStack]
        exact word_decrement_toNat _ 2 (by omega)
      have copyDs : copyState.segments .ds=0x7c0 :=
        (congrFun copyEntry.frame.segments .ds).trans ((congrFun preparedPost.segments .ds).trans rep.heap.ds)
      have copyEs : copyState.segments .es=0x7c0 :=
        (congrFun copyEntry.frame.segments .es).trans ((congrFun preparedPost.segments .es).trans es)
      have copySs : copyState.segments .ss=0x7c0 :=
        (congrFun copyEntry.frame.segments .ss).trans ((congrFun preparedPost.segments .ss).trans ss)
      have copyCs : copyState.segments .cs=0x7c0 :=
        (congrFun copyEntry.frame.segments .cs).trans ((congrFun preparedPost.segments .cs).trans cs)
      have copyForward : copyState.flags.direction=false := copyEntry.frame.direction.trans preparedForward
      have copySpare : ReaderSpareBytes copyState finish limit := by
        refine ⟨preparedSpare.ordered,preparedSpare.bounded,?_⟩
        intro offset above below
        rw [copyEntry.frame.memory,copyEntry.frame.segments]
        exact preparedSpare.bytes offset above below
      have copiedSpare := intern_copy_spare_bytes copySpare appendedWithin copyEntry.source copyEntry.destination
        copyEntry.counter copyForward copyDs copyEs resources.sourceEnd
      obtain ⟨copyCount,stateEq,ignoredWorld,ignoredEvents,outCode,copyPost,copyPrefix,ignoredCompatible⟩ :=
        admitted_intern_copy_three_parent_return transport
        copyEntry.source copyEntry.destination copyEntry.counter copyForward copyDs copyEs copySs copyCs
        resources.sourceEnd resources.destinationEnd resources.codeSeparate
        (by rw [copySpNat]; have bound := resources.stackSeparate; omega)
        (by rw [copySpNat]; omega) (intern_search_code preparedPost.code copyEntry.frame)
        copyEntry.entry copyStack copyCompatible copyTail
      rw [intern_name_new lookup]
      refine ⟨copiedSpare.ordered,copiedSpare.bounded,?_⟩
      intro offset above below
      rw [copyPost.memory,copyPost.segments]
      have copiedSegments : (internCopy copyState).segments=copyState.segments := (intern_copy_data_frame copyState).2.1
      simpa only [copiedSegments] using copiedSpare.bytes offset above below
  exact ⟨post,worldSame,eventSame,preserved,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternReaderSpareObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternReaderSpareObservedDraft.admitted_intern_reader_spare_original_parent_return

namespace SectorLisp.X86.FirmwareAdmittedInternReaderResourcesObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternReaderSpareObservedDraft
theorem admitted_intern_reader_original_resources_parent_return {reader : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {out : State} {after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected
      (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      count st out world after events) :
    world=after ∧ events=[] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out after
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit ∧ Compatible out after := by
  have localRoom : 16≤budget := allowance
  have room := resources.stackRoom
  have names := AssemblyReader.reader_name_frame_intern reader token
  have table := resources.table
  have initialTable : reader.finish<(st.regs .sp).toNat-2 := by have monotone := names.1; omega
  have atomicBelow : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  have start : (st.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [rep.evaluation.heap.frontier,encodeCell_toNat rep.evaluation.heap.capacity]
  have countBound : token.length+1<65536 := by omega
  have appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval st (32768+4*reader.eval.data.next) reader.finish token := by
    intro missing
    have appendWithin : reader.finish+token.length+1≤limit := by simpa only [intern_name_new missing] using within
    exact reader_append_resources_of_budget missing resources allowance sourceRoom
      (reader_append_memory_of_spare spare appendWithin codeSeparate fieldsFrontier)
  obtain ⟨post,worldEq,eventEq,preserved,compatible⟩ :=
    admitted_intern_reader_spare_original_parent_return transport spare separate within
    rep.evaluation tokenRep rep.symbols nonempty start destination countBound code entry es forward zero cs ss
    (by omega) resources.stackUpper atomicBelow (Or.inr (by have upper := resources.stackUpper; omega))
    initialTable appendResources initial run
  refine ⟨worldEq,eventEq,?_,preserved,compatible⟩
  rw [←worldEq]
  exact intern_reader_post rep start destination countBound post

end SectorLisp.X86.FirmwareAdmittedInternReaderResourcesObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedInternReaderResourcesObservedDraft.admitted_intern_reader_original_resources_parent_return
namespace SectorLisp.X86.FirmwareAdmittedReadDispatchObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. This standalone small host uses the qualified
common CPU provider by real import, without copying any common declaration.
The actual185 CMP and187 JE preserve the original natural-parent suffix. -/
private theorem compare_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (185+i))++suffix)=
      some (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))),2) := by
  cases suffix <;> rfl

private theorem branch_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (187+i))++suffix)=
      some (.base (.base (.core (.branch .equal (BitVec.ofNat 16 99)))),2) := by
  cases suffix <;> rfl

/-- Both real CPU heads are consumed from the SAME parent observation.
The branch target is actual288 or189; no selected branch or auxiliary is input. -/
theorem admitted_read_dispatch_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (stack : before.regs .sp=original.regs .sp) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (getObjectDispatch before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getObjectDispatch before) out world after events ∧
      RuntimeCodeLoaded (getObjectDispatch before) ∧
      GetObjectDispatchPost before (getObjectDispatch before) ∧
      (getObjectDispatch before).regs .sp=original.regs .sp ∧
      Compatible (getObjectDispatch before) world ∧
      ArchitectureCore.Steps 2 before (getObjectDispatch before) := by
  have compareStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=
      some (getObjectCompare before) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window
      (instruction := .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))))
      (length := 2) code 185 2 entry (by decide) (by decide)
    exact compare_certificate
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head compareStep active run
  have compareCode : RuntimeCodeLoaded (getObjectCompare before) := code
  have compareEntry : (getObjectCompare before).ip=187 := by
    change before.ip+2=187
    rw [entry]
    rfl
  have compareStack : (getObjectCompare before).regs .sp=original.regs .sp := stack
  have compareActive : ¬(original.regs .sp).toNat<((getObjectCompare before).regs .sp).toNat :=
    by rw [compareStack]; omega
  have branchStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (getObjectCompare before)=
      some (getObjectDispatch before) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window
      (instruction := .base (.base (.core (.branch .equal (BitVec.ofNat 16 99)))))
      (length := 2) compareCode 187 2 compareEntry (by decide) (by decide)
    exact branch_certificate
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head branchStep compareActive firstTail
  have first : RuntimeCore.Step before (getObjectCompare before) := ⟨firstAux,compareStep firstAux⟩
  have second : RuntimeCore.Step (getObjectCompare before) (getObjectDispatch before) :=
    ⟨secondAux,branchStep secondAux⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (getObjectDispatch before) world world [] :=
    .cpu active first firstFrame (.cpu compareActive second secondFrame (.zero _ _))
  have compatible := transport.cpu (transport.cpu initial first firstFrame) second secondFrame
  have full := get_object_dispatch_execution code entry world
  exact ⟨remaining,by omega,actualPrefix,tail,full.2.2.1,full.2.2.2.1,
    (congrFun full.2.2.2.1.registers .sp).trans stack,compatible,full.1⟩

end SectorLisp.X86.FirmwareAdmittedReadDispatchObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadDispatchObservedDraft.admitted_read_dispatch_two_parent_suffix

namespace SectorLisp.X86.FirmwareAdmittedGetObjectAtomSpareObservedDraft
open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReadDispatchObservedDraft FirmwareAdmittedInternReaderResourcesObservedDraft
theorem admitted_get_object_atom_original_resources_parent_return {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {st : State} {world : BiosWorld}
    {token : List Byte} {budget limit : Nat}
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg st .al=40 ↔ token=[40]) (notOpening : token≠[40])
    (code : RuntimeCodeLoaded st) (entry : st.ip=185) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {count : Nat} {out : State} {after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected
      (fun current => (st.regs .sp).toNat<(current.regs .sp).toNat)
      count st out world after events) :
    world=after ∧ events=[] ∧
      AssemblyReader.ReadObject context token reader (AssemblyReader.internState reader token)
        (.atom (internName token reader.records reader.finish).symbol) [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) st out after
        (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit ∧ Compatible out after := by
  obtain ⟨remaining,cost,actualPrefix,tail,loaded,frame,stack,compatible,steps⟩ :=
    admitted_read_dispatch_two_parent_suffix transport code entry (Eq.refl _) initial run
  have actualRun : AdmittedBiosUntil Protected
      (fun current => ((getObjectDispatch st).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (getObjectDispatch st) out world after events := by
    simpa only [stack] using tail
  have notByte : ¬readByteReg st .al=BitVec.ofNat 8 40 := fun actual => notOpening (classification.mp actual)
  have internEntry : (getObjectDispatch st).ip=189 := by simpa only [if_neg notByte] using frame.entry
  have actualResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      ((getObjectDispatch st).regs .sp).toNat budget := by simpa only [frame.registers] using resources
  have actualRep : AssemblyReaderRep reader (getObjectDispatch st) world :=
    ⟨get_object_dispatch_eval_memory rep.evaluation frame,get_object_symbol_scan rep.symbols frame,
      by simpa only [readByteReg,frame.registers] using rep.pending,rep.environment⟩
  have actualDestination : ((getObjectDispatch st).regs .di).toNat=32768+4*reader.eval.data.next+token.length := by
    simpa only [frame.registers] using destination
  have actualZero : readByteReg (getObjectDispatch st) .bh=0 := by
    simpa only [readByteReg,frame.registers] using zero
  obtain ⟨worldEq,eventEq,post,preserved,lastCompatible⟩ :=
    admitted_intern_reader_original_resources_parent_return actualResources allowance
    (get_object_dispatch_spare_bytes spare frame) (by simpa only [frame.registers] using separate) within sourceRoom
    codeSeparate fieldsFrontier actualRep (get_object_token_rep tokenRep frame) nonempty actualDestination
    loaded internEntry (by simpa only [frame.segments] using es) (frame.direction.trans forward) actualZero
    (by simpa only [frame.segments] using cs) (by simpa only [frame.segments] using ss)
    transport compatible actualRun
  exact ⟨worldEq,eventEq,AssemblyReader.ReadObject.atom notOpening nonempty,
    get_object_dispatch_reader_post frame post,preserved,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedGetObjectAtomSpareObservedDraft
#print axioms SectorLisp.X86.FirmwareAdmittedGetObjectAtomSpareObservedDraft.admitted_get_object_atom_original_resources_parent_return
