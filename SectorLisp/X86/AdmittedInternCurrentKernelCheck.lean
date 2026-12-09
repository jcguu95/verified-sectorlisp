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

namespace SectorLisp.X86.FirmwareAdmittedInternEntryObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. Consume actual native Intern steps directly
from the original natural-parent Until. Existing pure posts calibrate these
same states; no Raw prefix or chosen lookup/copy result is inverted. -/
theorem admitted_intern_preparation_four_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=190)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary remaining, count=remaining+4 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        4 before (internPreparation4 auxiliary before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internPreparation4 auxiliary before) out world after events ∧
      InternPreparationPost before (internPreparation4 auxiliary before) ∧
      Compatible (internPreparation4 auxiliary before) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active0 : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have fixed0 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .lengthStart) (internSiteLength .lengthStart) (before)=internPreparation1 before := by
    intro auxiliary
    rfl
  have cert0 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (before)=some (internPreparation1 before) := by
    intro auxiliary
    simpa only [fixed0 auxiliary] using intern_site_step code .lengthStart entry auxiliary
  obtain ⟨aux0,n0,c0,f0,t0⟩ :=
    admitted_until_cpu_choices_head cert0 active0 run
  have step0 : RuntimeCore.Step (before) (internPreparation1 before) := ⟨aux0,cert0 aux0⟩
  have code1 : RuntimeCodeLoaded (internPreparation1 before) := code
  have ip1 : (internPreparation1 before).ip=192 := by
    change (before).ip+2=192
    rw [entry]
    rfl
  have sp1 : (internPreparation1 before).regs .sp=before.regs .sp := rfl
  have active1 : ¬(original.regs .sp).toNat<((internPreparation1 before).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have fixed1 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .subtractStart) (internSiteLength .subtractStart) (internPreparation1 before)=internPreparation2 before := by
    intro auxiliary
    rfl
  have cert1 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (internPreparation1 before)=some (internPreparation2 before) := by
    intro auxiliary
    simpa only [fixed1 auxiliary] using intern_site_step code1 .subtractStart ip1 auxiliary
  obtain ⟨aux1,n1,c1,f1,t1⟩ :=
    admitted_until_cpu_choices_head cert1 active1 t0
  have step1 : RuntimeCore.Step (internPreparation1 before) (internPreparation2 before) := ⟨aux1,cert1 aux1⟩
  have code2 : RuntimeCodeLoaded (internPreparation2 before) := code
  have ip2 : (internPreparation2 before).ip=194 := by
    change (internPreparation1 before).ip+2=194
    rw [ip1]
    rfl
  have sp2 : (internPreparation2 before).regs .sp=before.regs .sp := rfl
  have active2 : ¬(original.regs .sp).toNat<((internPreparation2 before).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have fixed2 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .includeNul) (internSiteLength .includeNul) (internPreparation2 before)=internPreparation3 before := by
    intro auxiliary
    rfl
  have cert2 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (internPreparation2 before)=some (internPreparation3 before) := by
    intro auxiliary
    simpa only [fixed2 auxiliary] using intern_site_step code2 .includeNul ip2 auxiliary
  obtain ⟨aux2,n2,c2,f2,t2⟩ :=
    admitted_until_cpu_choices_head cert2 active2 t1
  have step2 : RuntimeCore.Step (internPreparation2 before) (internPreparation3 before) := ⟨aux2,cert2 aux2⟩
  have code3 : RuntimeCodeLoaded (internPreparation3 before) := code
  have ip3 : (internPreparation3 before).ip=195 := by
    change (internPreparation2 before).ip+1=195
    rw [ip2]
    rfl
  have sp3 : (internPreparation3 before).regs .sp=before.regs .sp := rfl
  have active3 : ¬(original.regs .sp).toNat<((internPreparation3 before).regs .sp).toNat := by
    rw [sp3]
    exact active0
  obtain ⟨auxiliary,remaining,c3,f3,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code3 .resetCandidate ip3) active3 t2
  change OutsideInterpreterWriteFrame (internPreparation3 before) (internPreparation4 auxiliary before) at f3
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (internPreparation4 auxiliary before) out world after events at tail
  have step3 : RuntimeCore.Step (internPreparation3 before) (internPreparation4 auxiliary before) :=
    ⟨auxiliary,intern_site_step code3 .resetCandidate ip3 auxiliary⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      4 before (internPreparation4 auxiliary before) world world [] :=
    .cpu active0 step0 f0 (.cpu active1 step1 f1
      (.cpu active2 step2 f2 (.cpu active3 step3 f3 (.zero _ _))))
  have compatible := transport.cpu
    (transport.cpu (transport.cpu (transport.cpu initial step0 f0) step1 f1) step2 f2) step3 f3
  exact ⟨auxiliary,remaining,by omega,actualPrefix,tail,intern_preparation_post entry auxiliary,compatible⟩

/-- Original typed Intern inputs produce the full197 candidate-loop entry
from five real CPU heads of this very parent observation. Original saved
pointer, counter, caller words, heap/cache and ordered records are retained. -/
theorem admitted_intern_entry_five_parent_full_post
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {original before out : State}
    {count scratch finish : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (tokenRep : ScratchTokenRep before scratch token)
    (scanRep : SymbolScanRep before 0 records finish)
    (scratchStart : (before.regs .cx).toNat=scratch)
    (scratchFinish : (before.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536) (code : RuntimeCodeLoaded before) (entry : before.ip=189)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(before.regs .sp).toNat-2 ∨ (before.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(before.regs .sp).toNat-2)
    (stack : before.regs .sp=original.regs .sp) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ auxiliary remaining, count=remaining+5 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        5 before (internPreparation4 auxiliary (internSave before)) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internPreparation4 auxiliary (internSave before)) out world after events ∧
      InternEntryCallerPost semantic before (internPreparation4 auxiliary (internSave before))
        scratch finish token records ∧
      Compatible (internPreparation4 auxiliary (internSave before)) world := by
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by rw [stack]; omega
  obtain ⟨saveAux,saveRemaining,saveCost,saveFrame,saveTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .save entry) active run
  change OutsideInterpreterWriteFrame before (internSave before) at saveFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    saveRemaining (internSave before) out world after events at saveTail
  have saveStep : RuntimeCore.Step before (internSave before) :=
    ⟨saveAux,intern_site_step code .save entry saveAux⟩
  have saved := intern_save_represented_execution rep tokenRep scanRep scratchStart scratchFinish
    code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate world
  have savePost := saved.2.2.1
  have saveStack : (internSave before).regs .sp=original.regs .sp-2 := by rw [savePost.stack,stack]
  have saveNumber : ((internSave before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [savePost.stack]
    simpa using word_decrement_toNat (before.regs .sp) 2 (by omega)
  have saveUpper : ((internSave before).regs .sp).toNat+1<32768 := by
    rw [saveNumber]
    omega
  have saveCompatible := transport.cpu initial saveStep saveFrame
  obtain ⟨auxiliary,remaining,prepCost,prepPrefix,tail,prepPost,compatible⟩ :=
    admitted_intern_preparation_four_parent_suffix transport savePost.code savePost.entry
      saveStack saveUpper saveCompatible saveTail
  let prepared := internPreparation4 auxiliary (internSave before)
  have typed := intern_preparation_eval_memory savePost.representation prepPost
  change EvalMemoryRep (internPreparedState semantic before) prepared at typed
  have countNat : (prepared.regs .bp).toNat=token.length+1 :=
    intern_preparation_count prepPost savePost.scratchStart savePost.scratchFinish countBound
  have counter : prepared.regs .bp=BitVec.ofNat 16 (token.length+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [countNat,BitVec.toNat_ofNat]
    omega
  have preparedCode : RuntimeCodeLoaded prepared := by
    unfold RuntimeCodeLoaded
    rw [prepPost.memory,prepPost.segments]
    exact savePost.code
  have savedSp : prepared.regs .sp=(internSave before).regs .sp := prepPost.registers .sp (by decide) (by decide)
  have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
    simp only [loadWord,prepPost.memory,prepPost.segments,savedSp]
    exact savePost.savedPointer
  have post : InternEntryCallerPost semantic before prepared scratch finish token records := by
    refine ⟨typed,intern_preparation_token savePost.tokenRep prepPost,
      intern_preparation_symbol_scan savePost.scanRep prepPost,preparedCode,prepPost.entry,savedSp.trans savePost.stack,
      preparedSaved,counter,prepPost.candidateWord,?_,prepPost.segments.trans savePost.segments,
      prepPost.direction.trans (congrArg (fun flags => flags.direction) savePost.flags),
      prepPost.interrupt.trans (congrArg (fun flags => flags.interrupt) savePost.flags),
      prepPost.trap.trans (congrArg (fun flags => flags.trap) savePost.flags),?_⟩
    · intro reg notSp notBp notDi
      exact (prepPost.registers reg notBp notDi).trans (savePost.registers reg notSp)
    · intro offset above bounded
      have word : loadWord prepared .ss offset=loadWord (internSave before) .ss offset := by
        unfold loadWord
        rw [prepPost.memory,prepPost.segments]
      exact word.trans (savePost.callerWords offset above bounded)
  have savePrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (internSave before) world world [] := .cpu active saveStep saveFrame (.zero _ _)
  exact ⟨auxiliary,remaining,by omega,savePrefix.append_prefix prepPrefix,tail,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternEntryObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternEntryObservedDraft.admitted_intern_preparation_four_parent_suffix
#print axioms SectorLisp.X86.FirmwareAdmittedInternEntryObservedDraft.admitted_intern_entry_five_parent_full_post


namespace SectorLisp.X86.FirmwareAdmittedInternCandidateObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. POP/PUSH and candidate byte comparison are
consumed from the original natural-parent trace, not from a chosen search
result. Each actual CPU outside frame and remaining suffix is retained. -/
theorem admitted_intern_reload_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=197)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=remaining+2 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (internCandidateReload2 before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internCandidateReload2 before) out world after events ∧
      RuntimeCodeLoaded (internCandidateReload2 before) ∧
      InternCandidateReloadPost before (internCandidateReload2 before) ∧
      Compatible (internCandidateReload2 before) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .reload entry) active run
  change OutsideInterpreterWriteFrame before (internCandidateReload1 before) at firstFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    firstCount (internCandidateReload1 before) out world after events at firstTail
  have nextCode : RuntimeCodeLoaded (internCandidateReload1 before) := code
  have nextEntry : (internCandidateReload1 before).ip=198 := by
    change before.ip+1=198
    rw [entry]
    rfl
  have nextStack : (internCandidateReload1 before).regs .sp=original.regs .sp := by
    change before.regs .sp+2=original.regs .sp
    rw [stack]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
    omega
  have nextActive : ¬(original.regs .sp).toNat<((internCandidateReload1 before).regs .sp).toNat :=
    by rw [nextStack]; omega
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step nextCode .resave nextEntry) nextActive firstTail
  change OutsideInterpreterWriteFrame (internCandidateReload1 before) (internCandidateReload2 before) at secondFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (internCandidateReload2 before) out world after events at tail
  have first : RuntimeCore.Step before (internCandidateReload1 before) :=
    ⟨firstAux,intern_site_step code .reload entry firstAux⟩
  have second : RuntimeCore.Step (internCandidateReload1 before) (internCandidateReload2 before) :=
    ⟨secondAux,intern_site_step nextCode .resave nextEntry secondAux⟩
  have steps : RuntimeCore.Steps 2 before (internCandidateReload2 before) :=
    .succ first (.succ second (.zero _))
  obtain ⟨ignored,existsRun,existsBios,existsCode,existsPost,all⟩ :=
    intern_candidate_reload_execution code entry world
  obtain ⟨prefixBios,restoredCode,post⟩ :=
    all (internCandidateReload2 before) (ArchitectureCore.base_steps_lift steps)
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (internCandidateReload2 before) world world [] :=
    .cpu active first firstFrame (.cpu nextActive second secondFrame (.zero _ _))
  exact ⟨remaining,by omega,actualPrefix,tail,restoredCode,post,
    transport.cpu (transport.cpu initial first firstFrame) second secondFrame⟩

/-- The actual candidate byte determines copy219 or compare207. The token
pointer, count and candidate word follow original instructions; no lookup
success or expected branch flag is a premise. -/
theorem admitted_intern_candidate_four_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=199) (zero : readByteReg before .bh=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=remaining+4 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        4 before (internCandidateTail4 before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internCandidateTail4 before) out world after events ∧
      RuntimeCodeLoaded (internCandidateTail4 before) ∧
      InternCandidateTailPost before (internCandidateTail4 before) ∧
      Compatible (internCandidateTail4 before) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active0 : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  have fixed0 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .count) (internSiteLength .count) (before)=internCandidateTail1 before := by
    intro auxiliary
    rfl
  have cert0 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (before)=some (internCandidateTail1 before) := by
    intro auxiliary
    simpa only [fixed0 auxiliary] using intern_site_step code .count entry auxiliary
  obtain ⟨aux0,n0,c0,f0,t0⟩ :=
    admitted_until_cpu_choices_head cert0 active0 run
  have step0 : RuntimeCore.Step (before) (internCandidateTail1 before) := ⟨aux0,cert0 aux0⟩
  have code1 : RuntimeCodeLoaded (internCandidateTail1 before) := code
  have ip1 : (internCandidateTail1 before).ip=201 := by
    change (before).ip+2=201
    rw [entry]
    rfl
  have sp1 : (internCandidateTail1 before).regs .sp=before.regs .sp := rfl
  have active1 : ¬(original.regs .sp).toNat<((internCandidateTail1 before).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have fixed1 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .candidate) (internSiteLength .candidate) (internCandidateTail1 before)=internCandidateTail2 before := by
    intro auxiliary
    rfl
  have cert1 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (internCandidateTail1 before)=some (internCandidateTail2 before) := by
    intro auxiliary
    simpa only [fixed1 auxiliary] using intern_site_step code1 .candidate ip1 auxiliary
  obtain ⟨aux1,n1,c1,f1,t1⟩ :=
    admitted_until_cpu_choices_head cert1 active1 t0
  have step1 : RuntimeCore.Step (internCandidateTail1 before) (internCandidateTail2 before) := ⟨aux1,cert1 aux1⟩
  have code2 : RuntimeCodeLoaded (internCandidateTail2 before) := code
  have ip2 : (internCandidateTail2 before).ip=203 := by
    change (internCandidateTail1 before).ip+2=203
    rw [ip1]
    rfl
  have sp2 : (internCandidateTail2 before).regs .sp=before.regs .sp := rfl
  have active2 : ¬(original.regs .sp).toNat<((internCandidateTail2 before).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have fixed2 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .compareEmpty) (internSiteLength .compareEmpty) (internCandidateTail2 before)=internCandidateTail3 before := by
    intro auxiliary
    rfl
  have cert2 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (internCandidateTail2 before)=some (internCandidateTail3 before) := by
    intro auxiliary
    simpa only [fixed2 auxiliary] using intern_site_step code2 .compareEmpty ip2 auxiliary
  obtain ⟨aux2,n2,c2,f2,t2⟩ :=
    admitted_until_cpu_choices_head cert2 active2 t1
  have step2 : RuntimeCore.Step (internCandidateTail2 before) (internCandidateTail3 before) := ⟨aux2,cert2 aux2⟩
  have code3 : RuntimeCodeLoaded (internCandidateTail3 before) := code
  have ip3 : (internCandidateTail3 before).ip=205 := by
    change (internCandidateTail2 before).ip+2=205
    rw [ip2]
    rfl
  have sp3 : (internCandidateTail3 before).regs .sp=before.regs .sp := rfl
  have active3 : ¬(original.regs .sp).toNat<((internCandidateTail3 before).regs .sp).toNat := by
    rw [sp3]
    exact active0
  have fixed3 : ∀ auxiliary, RuntimeCore.execute auxiliary
      (internSiteInstruction .emptyBranch) (internSiteLength .emptyBranch) (internCandidateTail3 before)=internCandidateTail4 before := by
    intro auxiliary
    rfl
  have cert3 : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (internCandidateTail3 before)=some (internCandidateTail4 before) := by
    intro auxiliary
    simpa only [fixed3 auxiliary] using intern_site_step code3 .emptyBranch ip3 auxiliary
  obtain ⟨aux3,remaining,c3,f3,tail⟩ :=
    admitted_until_cpu_choices_head cert3 active3 t2
  have step3 : RuntimeCore.Step (internCandidateTail3 before) (internCandidateTail4 before) := ⟨aux3,cert3 aux3⟩
  have steps : RuntimeCore.Steps 4 before (internCandidateTail4 before) :=
    .succ step0 (.succ step1 (.succ step2 (.succ step3 (.zero _))))
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ :=
    intern_candidate_tail_execution code entry zero world
  obtain ⟨prefixBios,post⟩ := all (internCandidateTail4 before) (ArchitectureCore.base_steps_lift steps)
  have loaded : RuntimeCodeLoaded (internCandidateTail4 before) := by
    intro i inside
    rw [post.memory,post.segments]
    exact code i inside
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      4 before (internCandidateTail4 before) world world [] :=
    .cpu active0 step0 f0 (.cpu active1 step1 f1
      (.cpu active2 step2 f2 (.cpu active3 step3 f3 (.zero _ _))))
  have compatible := transport.cpu
    (transport.cpu (transport.cpu (transport.cpu initial step0 f0) step1 f1) step2 f2) step3 f3
  exact ⟨remaining,by omega,actualPrefix,tail,loaded,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternCandidateObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidateObservedDraft.admitted_intern_reload_two_parent_suffix
#print axioms SectorLisp.X86.FirmwareAdmittedInternCandidateObservedDraft.admitted_intern_candidate_four_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternCopyObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. Native REP219 remains one interpreter edge.
Its copied table bytes, restored saved word and actual caller RET are derived
from this same parent trace. No successful copy, count or endpoint is input. -/
theorem admitted_intern_copy_three_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count scratch finish length : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 finish)
    (counter : before.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : before.flags.direction=false)
    (ds : before.segments .ds=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0) (cs : before.segments .cs=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768)
    (codeSeparate : 471≤finish) (stackSeparate : finish+length+1≤(before.regs .sp).toNat)
    (stackBound : (before.regs .sp).toNat+3<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=219)
    (stack : before.regs .sp=original.regs .sp-2) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=3 ∧ out=internCopyReturn before ∧ world=after ∧ events=[] ∧
      RuntimeCodeLoaded out ∧ InternCopyReturnPost before out ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        3 before out world world [] ∧
      Compatible out after := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨copyAux,copyRemaining,copyCost,copyFrame,copyTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .copyName entry) active run
  change OutsideInterpreterWriteFrame before (internCopy before) at copyFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    copyRemaining (internCopy before) out world after events at copyTail
  have copyStep : RuntimeCore.Step before (internCopy before) :=
    ⟨copyAux,intern_site_step code .copyName entry copyAux⟩
  have copyCode := intern_copy_runtime_loaded code cs source destination counter forward ds es
    sourceEnd destinationEnd codeSeparate
  have copyStack : (internCopy before).regs .sp=before.regs .sp :=
    (intern_copy_data_frame before).1 .sp (by decide) (by decide) (by decide)
  have copyActive : ¬(original.regs .sp).toNat<((internCopy before).regs .sp).toNat :=
    by rw [copyStack]; exact active
  have copyEntry : (internCopy before).ip=221 := by
    rw [internCopy,execute_repMovsb]
    change before.ip+2=221
    rw [entry]
    rfl
  obtain ⟨popAux,popRemaining,popCost,popFrame,popTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step copyCode .restore copyEntry) copyActive copyTail
  change OutsideInterpreterWriteFrame (internCopy before) (internRestoreFrontier before) at popFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    popRemaining (internRestoreFrontier before) out world after events at popTail
  have popStep : RuntimeCore.Step (internCopy before) (internRestoreFrontier before) :=
    ⟨popAux,intern_site_step copyCode .restore copyEntry popAux⟩
  have popCode : RuntimeCodeLoaded (internRestoreFrontier before) := copyCode
  have popEntry : (internRestoreFrontier before).ip=222 := by
    change (internCopy before).ip+1=222
    rw [copyEntry]
    rfl
  have popStack : (internRestoreFrontier before).regs .sp=original.regs .sp := by
    change (internCopy before).regs .sp+2=original.regs .sp
    rw [copyStack,stack]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
    omega
  have popActive : ¬(original.regs .sp).toNat<((internRestoreFrontier before).regs .sp).toNat :=
    by rw [popStack]; omega
  obtain ⟨retAux,remaining,retCost,retFrame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step popCode .returnCaller popEntry) popActive popTail
  change OutsideInterpreterWriteFrame (internRestoreFrontier before) (internCopyReturn before) at retFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (internCopyReturn before) out world after events at tail
  have retStep : RuntimeCore.Step (internRestoreFrontier before) (internCopyReturn before) :=
    ⟨retAux,intern_site_step popCode .returnCaller popEntry retAux⟩
  have crossed : (original.regs .sp).toNat<((internCopyReturn before).regs .sp).toNat := by
    change (original.regs .sp).toNat<((internRestoreFrontier before).regs .sp+2).toNat
    rw [popStack]
    simp only [BitVec.toNat_add,two]
    omega
  have stopped : remaining=0 ∧ out=internCopyReturn before ∧ after=world ∧ events=[] := by
    cases tail with
    | done stopped => exact ⟨rfl,rfl,rfl,rfl⟩
    | cpu guard step frame rest => exact False.elim (guard crossed)
    | service guard call rest => exact False.elim (guard crossed)
  have countThree : count=3 := by have zero := stopped.1; omega
  have full := intern_copy_return_execution source destination counter forward ds es ss cs
    sourceEnd destinationEnd codeSeparate stackSeparate stackBound code entry world
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      3 before (internCopyReturn before) world world [] :=
    .cpu active copyStep copyFrame (.cpu copyActive popStep popFrame
      (.cpu popActive retStep retFrame (.zero _ _)))
  have compatible := transport.cpu (transport.cpu (transport.cpu initial copyStep copyFrame)
    popStep popFrame) retStep retFrame
  refine ⟨countThree,stopped.2.1,stopped.2.2.1.symm,stopped.2.2.2,?_,?_,?_,?_⟩
  · rw [stopped.2.1]
    exact full.2.2.1
  · rw [stopped.2.1]
    exact full.2.2.2.1
  · rw [stopped.2.1]
    exact actualPrefix
  · rw [stopped.2.1,stopped.2.2.1]
    exact compatible

end SectorLisp.X86.FirmwareAdmittedInternCopyObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCopyObservedDraft.admitted_intern_copy_three_parent_return


namespace SectorLisp.X86.FirmwareAdmittedInternCompareObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

def actualInternCompareBranch (before : State) : State :=
  execute (.branch .equal (BitVec.ofNat 16 10)) 2 (FullCore.execute .repeCmpsb 2 before)

/- SOURCE_ONLY / UNCOMPILED. The actual REPE result chooses found221 or
mismatch211. No matching flag, selected candidate or comparison length is
assumed. REPE stays one actual interpreter instruction, with its real frame. -/
theorem admitted_intern_compare_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=207)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=remaining+2 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (actualInternCompareBranch before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (actualInternCompareBranch before) out world after events ∧
      RuntimeCodeLoaded (actualInternCompareBranch before) ∧
      (actualInternCompareBranch before).ip=
        (if (FullCore.execute .repeCmpsb 2 before).flags.zero then 221 else 211) ∧
      (actualInternCompareBranch before).memory=before.memory ∧
      (actualInternCompareBranch before).segments=before.segments ∧
      (actualInternCompareBranch before).regs .sp=before.regs .sp ∧
      Compatible (actualInternCompareBranch before) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .compareName entry) active run
  change OutsideInterpreterWriteFrame before (FullCore.execute .repeCmpsb 2 before) at firstFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    firstCount (FullCore.execute .repeCmpsb 2 before) out world after events at firstTail
  have compareStack : (FullCore.execute .repeCmpsb 2 before).regs .sp=before.regs .sp :=
    intern_repe_register_frame (before.regs .cx).toNat before .sp (by decide) (by decide) (by decide)
  have compareMemory : (FullCore.execute .repeCmpsb 2 before).memory=before.memory :=
    (repeCmpsbLoop_frame (before.regs .cx).toNat before).1
  have compareSegments : (FullCore.execute .repeCmpsb 2 before).segments=before.segments :=
    (repeCmpsbLoop_frame (before.regs .cx).toNat before).2.1
  have compareCode : RuntimeCodeLoaded (FullCore.execute .repeCmpsb 2 before) := by
    intro i inside
    rw [compareMemory,compareSegments]
    exact code i inside
  have compareEntry : (FullCore.execute .repeCmpsb 2 before).ip=209 := by
    change before.ip+2=209
    rw [entry]
    rfl
  have compareActive : ¬(original.regs .sp).toNat<((FullCore.execute .repeCmpsb 2 before).regs .sp).toNat :=
    by rw [compareStack]; exact active
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step compareCode .matchBranch compareEntry) compareActive firstTail
  change OutsideInterpreterWriteFrame (FullCore.execute .repeCmpsb 2 before)
    (actualInternCompareBranch before) at secondFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (actualInternCompareBranch before) out world after events at tail
  have first : RuntimeCore.Step before (FullCore.execute .repeCmpsb 2 before) :=
    ⟨firstAux,intern_site_step code .compareName entry firstAux⟩
  have second : RuntimeCore.Step (FullCore.execute .repeCmpsb 2 before)
      (actualInternCompareBranch before) :=
    ⟨secondAux,intern_site_step compareCode .matchBranch compareEntry secondAux⟩
  have branchMemory : (actualInternCompareBranch before).memory=(FullCore.execute .repeCmpsb 2 before).memory := by
    change (execute (.branch .equal (BitVec.ofNat 16 10)) 2 (FullCore.execute .repeCmpsb 2 before)).memory=_
    simp only [execute]
    split <;> rfl
  have branchSegments : (actualInternCompareBranch before).segments=(FullCore.execute .repeCmpsb 2 before).segments := by
    change (execute (.branch .equal (BitVec.ofNat 16 10)) 2 (FullCore.execute .repeCmpsb 2 before)).segments=_
    simp only [execute]
    split <;> rfl
  have branchStack : (actualInternCompareBranch before).regs .sp=(FullCore.execute .repeCmpsb 2 before).regs .sp := by
    change (execute (.branch .equal (BitVec.ofNat 16 10)) 2 (FullCore.execute .repeCmpsb 2 before)).regs .sp=_
    simp only [execute]
    split <;> rfl
  have target : (actualInternCompareBranch before).ip=
      if (FullCore.execute .repeCmpsb 2 before).flags.zero then 221 else 211 := by
    change (execute (.branch .equal (BitVec.ofNat 16 10)) 2 (FullCore.execute .repeCmpsb 2 before)).ip=_
    cases flag : (FullCore.execute .repeCmpsb 2 before).flags.zero <;>
      simp only [execute,conditionHolds,flag,setIp,compareEntry] <;> rfl
  have loaded : RuntimeCodeLoaded (actualInternCompareBranch before) := by
    intro i inside
    rw [branchMemory,branchSegments]
    exact compareCode i inside
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (actualInternCompareBranch before) world world [] :=
    .cpu active first firstFrame (.cpu compareActive second secondFrame (.zero _ _))
  exact ⟨remaining,by omega,actualPrefix,tail,loaded,target,
    branchMemory.trans compareMemory,branchSegments.trans compareSegments,
    branchStack.trans compareStack,
    transport.cpu (transport.cpu initial first firstFrame) second secondFrame⟩

end SectorLisp.X86.FirmwareAdmittedInternCompareObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternCompareObservedDraft.admitted_intern_compare_two_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternScanObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. The finite input consists only of actual ES:DI
bytes through their first NUL. Every scan edge is extracted from the same
natural caller-SP trace; neither a successful scan nor a selected endpoint is input. -/
theorem admitted_intern_scan_two_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=214)
    (forward : before.flags.direction=false) (zero : readByteReg before .al=0)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=remaining+2 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (internScan2 before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internScan2 before) out world after events ∧
      InternScanStepPost before (internScan2 before) ∧
      Compatible (internScan2 before) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨firstAux,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .scan entry) active run
  change OutsideInterpreterWriteFrame before (internScan1 before) at firstFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    firstCount (internScan1 before) out world after events at firstTail
  have firstCode : RuntimeCodeLoaded (internScan1 before) := code
  have firstEntry : (internScan1 before).ip=215 := by
    change before.ip+1=215
    rw [entry]
    rfl
  have firstStack : (internScan1 before).regs .sp=before.regs .sp := rfl
  have firstActive : ¬(original.regs .sp).toNat<((internScan1 before).regs .sp).toNat :=
    by rw [firstStack]; exact active
  obtain ⟨secondAux,remaining,secondCost,secondFrame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step firstCode .scanBranch firstEntry) firstActive firstTail
  change OutsideInterpreterWriteFrame (internScan1 before) (internScan2 before) at secondFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (internScan2 before) out world after events at tail
  have first : RuntimeCore.Step before (internScan1 before) :=
    ⟨firstAux,intern_site_step code .scan entry firstAux⟩
  have second : RuntimeCore.Step (internScan1 before) (internScan2 before) :=
    ⟨secondAux,intern_site_step firstCode .scanBranch firstEntry secondAux⟩
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (internScan2 before) world world [] :=
    .cpu active first firstFrame (.cpu firstActive second secondFrame (.zero _ _))
  exact ⟨remaining,by omega,actualPrefix,tail,
    (intern_scan_step_execution code entry forward zero world).2.2.1,
    transport.cpu (transport.cpu initial first firstFrame) second secondFrame⟩

private theorem actual_scan_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1)=(base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1)=BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i)=_
  rw [BitVec.add_assoc]

private theorem actual_scan_bytes_tail {before next : State} {length : Nat}
    (bytes : NulScanBytes before (length+1)) (post : InternScanStepPost before next) :
    NulScanBytes next length := by
  constructor
  · intro i inside
    rw [post.memory,post.segments,post.destination,← actual_scan_word_succ]
    exact bytes.body (i+1) (by omega)
  · rw [post.memory,post.segments,post.destination,← actual_scan_word_succ]
    exact bytes.terminal

private theorem actual_scan_compose {before next out : State} {length : Nat}
    (first : InternScanStepPost before next) (tail : InternScanLoopPost next out length) :
    InternScanLoopPost before out (length+1) := by
  refine ⟨tail.entry,?_,tail.zero,?_,tail.memory.trans first.memory,
    tail.segments.trans first.segments,tail.direction.trans first.direction,
    tail.interrupt.trans first.interrupt,tail.trap.trans first.trap⟩
  · rw [tail.destination,first.destination,← actual_scan_word_succ]
  · intro reg apart
    exact (tail.registers reg apart).trans (first.registers reg apart)

theorem admitted_intern_nul_scan_parent_suffix {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) (length : Nat) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (upper : (st.regs .sp).toNat+1<32768)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) (2*(length+1)) st next world world [] ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining next out world after events ∧
      InternScanLoopPost st next length ∧ Compatible next world := by
  induction length generalizing count st with
  | zero =>
    have terminal : st.memory (physical (st.segments .es) (st.regs .di))=0 := by
      simpa using bytes.terminal
    obtain ⟨remaining,equal,observedPrefix,tail,post,compatible⟩ := admitted_intern_scan_two_parent_suffix transport code entry forward zero stack upper initial run
    have stopped : (internScan2 st).ip=217 := by simpa [terminal] using post.entry
    have result : InternScanLoopPost st (internScan2 st) 0 :=
      ⟨stopped,post.destination,post.zero.mpr terminal,post.registers,post.memory,
        post.segments,post.direction,post.interrupt,post.trap⟩
    exact ⟨internScan2 st,remaining,by omega,observedPrefix,tail,result,compatible⟩
  | succ length ih =>
    have nonzero : st.memory (physical (st.segments .es) (st.regs .di))≠BitVec.ofNat 8 0 := by
      simpa using bytes.body 0 (by omega)
    obtain ⟨remaining,equal,observedPrefix,tail,post,compatible⟩ := admitted_intern_scan_two_parent_suffix transport code entry forward zero stack upper initial run
    have nextCode : RuntimeCodeLoaded (internScan2 st) := by
      unfold RuntimeCodeLoaded
      rw [post.memory,post.segments]
      exact code
    have nextEntry : (internScan2 st).ip=214 := by simpa [nonzero] using post.entry
    have nextZero : readByteReg (internScan2 st) .al=0 := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [post.registers .ax (by decide)]
      exact zero
    have nextStack : (internScan2 st).regs .sp=original.regs .sp-2 :=
      (post.registers .sp (by decide)).trans stack
    have nextUpper : ((internScan2 st).regs .sp).toNat+1<32768 := by
      rw [post.registers .sp (by decide)]
      exact upper
    obtain ⟨next,rest,tailCost,tailPrefix,tailRun,tailPost,tailCompatible⟩ := ih
      (actual_scan_bytes_tail bytes post) nextCode nextEntry (post.direction.trans forward) nextZero nextStack nextUpper compatible tail
    refine ⟨next,rest,by omega,?_,tailRun,actual_scan_compose post tailPost,tailCompatible⟩
    have cost : 2*(length+1+1)=2+2*(length+1) := by omega
    rw [cost]
    simpa only [List.nil_append] using observedPrefix.append_prefix tailPrefix

end SectorLisp.X86.FirmwareAdmittedInternScanObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternScanObservedDraft.admitted_intern_scan_two_parent_suffix
#print axioms SectorLisp.X86.FirmwareAdmittedInternScanObservedDraft.admitted_intern_nul_scan_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternFoundObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

def actualInternFoundPop (before : State) : State := execute (.pop .cx) 1 before
def actualInternFoundReturn (before : State) : State := execute .ret 1 (actualInternFoundPop before)

structure ActualInternFoundPost (before out : State) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp+2)
  restored : out.regs .cx=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+4
  registers : ∀ reg, reg≠.cx → reg≠.sp → out.regs reg=before.regs reg
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  flags : out.flags=before.flags

/- SOURCE_ONLY / UNCOMPILED. The saved pointer and actual caller return word
are read from RAM, never supplied as an endpoint. The original stack bound
makes the RET's natural caller-depth crossing nonwrapping. -/
theorem admitted_intern_found_two_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=221)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+3<32768)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=2 ∧ out=actualInternFoundReturn before ∧ world=after ∧ events=[] ∧
      RuntimeCodeLoaded out ∧ ActualInternFoundPost before out ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        2 before out world world [] ∧ Compatible out after := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨popAux,popCount,popCost,popFrame,popTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .restore entry) active run
  change OutsideInterpreterWriteFrame before (actualInternFoundPop before) at popFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    popCount (actualInternFoundPop before) out world after events at popTail
  have popStep : RuntimeCore.Step before (actualInternFoundPop before) :=
    ⟨popAux,intern_site_step code .restore entry popAux⟩
  have popCode : RuntimeCodeLoaded (actualInternFoundPop before) := code
  have popEntry : (actualInternFoundPop before).ip=222 := by
    change before.ip+1=222
    rw [entry]
    rfl
  have popStack : (actualInternFoundPop before).regs .sp=original.regs .sp := by
    change before.regs .sp+2=original.regs .sp
    rw [stack]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
    omega
  have popActive : ¬(original.regs .sp).toNat<((actualInternFoundPop before).regs .sp).toNat :=
    by rw [popStack]; omega
  obtain ⟨retAux,remaining,retCost,retFrame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step popCode .returnCaller popEntry) popActive popTail
  change OutsideInterpreterWriteFrame (actualInternFoundPop before) (actualInternFoundReturn before) at retFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (actualInternFoundReturn before) out world after events at tail
  have retStep : RuntimeCore.Step (actualInternFoundPop before) (actualInternFoundReturn before) :=
    ⟨retAux,intern_site_step popCode .returnCaller popEntry retAux⟩
  have crossed : (original.regs .sp).toNat<((actualInternFoundReturn before).regs .sp).toNat := by
    change (original.regs .sp).toNat<((actualInternFoundPop before).regs .sp+2).toNat
    rw [popStack]
    simp only [BitVec.toNat_add,two]
    omega
  have stopped : remaining=0 ∧ out=actualInternFoundReturn before ∧ after=world ∧ events=[] := by
    cases tail with
    | done stopped => exact ⟨rfl,rfl,rfl,rfl⟩
    | cpu guard step frame rest => exact False.elim (guard crossed)
    | service guard call rest => exact False.elim (guard crossed)
  have post : ActualInternFoundPost before (actualInternFoundReturn before) := by
    refine ⟨rfl,rfl,?_,?_,rfl,rfl,rfl⟩
    · change before.regs .sp+2+2=before.regs .sp+4
      rw [BitVec.add_assoc]
      rfl
    · intro reg notCx notSp
      simp only [actualInternFoundReturn,actualInternFoundPop,execute,setReg,setIp,notCx,notSp,ite_false]
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      2 before (actualInternFoundReturn before) world world [] :=
    .cpu active popStep popFrame (.cpu popActive retStep retFrame (.zero _ _))
  have compatible := transport.cpu (transport.cpu initial popStep popFrame) retStep retFrame
  refine ⟨by have zero := stopped.1; omega,stopped.2.1,stopped.2.2.1.symm,stopped.2.2.2,?_,?_,?_,?_⟩
  · rw [stopped.2.1]
    exact code
  · rw [stopped.2.1]
    exact post
  · rw [stopped.2.1]
    exact actualPrefix
  · rw [stopped.2.1,stopped.2.2.1]
    exact compatible

end SectorLisp.X86.FirmwareAdmittedInternFoundObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternFoundObservedDraft.admitted_intern_found_two_parent_return


namespace SectorLisp.X86.FirmwareAdmittedInternJumpObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

private theorem actual_jump_data_frame (st : State) :
    (internCandidateJump st).regs=st.regs ∧
      (internCandidateJump st).memory=st.memory ∧
      (internCandidateJump st).segments=st.segments ∧
      (internCandidateJump st).flags=st.flags := by
  simp only [internCandidateJump, RuntimeCore.execute, setIp, true_and]

/- SOURCE_ONLY / UNCOMPILED. This is the actual native Runtime short JMP,
not a FullCore instruction. The original parent trace and all data survive. -/
theorem admitted_intern_jump_one_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld}
    {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=217)
    (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+1<32768)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        1 before (internCandidateJump before) world world [] ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (internCandidateJump before) out world after events ∧
      RuntimeCodeLoaded (internCandidateJump before) ∧
      (internCandidateJump before).ip=197 ∧
      (internCandidateJump before).regs=before.regs ∧
      (internCandidateJump before).memory=before.memory ∧
      (internCandidateJump before).segments=before.segments ∧
      (internCandidateJump before).flags=before.flags ∧
      Compatible (internCandidateJump before) world := by
  have registers : (internCandidateJump before).regs=before.regs := (actual_jump_data_frame before).1
  have memory : (internCandidateJump before).memory=before.memory := (actual_jump_data_frame before).2.1
  have segments : (internCandidateJump before).segments=before.segments := (actual_jump_data_frame before).2.2.1
  have flags : (internCandidateJump before).flags=before.flags := (actual_jump_data_frame before).2.2.2
  have loaded : RuntimeCodeLoaded (internCandidateJump before) := by
    intro index inside
    rw [memory,segments]
    exact code index inside
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .nextCandidate entry) active run
  change OutsideInterpreterWriteFrame before (internCandidateJump before) at frame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    remaining (internCandidateJump before) out world after events at tail
  have step : RuntimeCore.Step before (internCandidateJump before) :=
    ⟨auxiliary,intern_site_step code .nextCandidate entry auxiliary⟩
  have target : (internCandidateJump before).ip=197 := by
    change before.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65514=197
    rw [entry]
    rfl
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (internCandidateJump before) world world [] :=
    .cpu active step frame (.zero _ _)
  have compatible := transport.cpu initial step frame
  exact ⟨remaining,cost,actualPrefix,tail,loaded,target,
    registers,memory,segments,flags,compatible⟩

end SectorLisp.X86.FirmwareAdmittedInternJumpObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternJumpObservedDraft.admitted_intern_jump_one_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternMismatchObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- SOURCE_ONLY / UNCOMPILED. Actual JE209 fallthrough, DEC211 and XOR212
retain the real XOR auxiliary choice and the SAME natural caller-SP suffix.
The different flag is the original local branch input; no scan success is input. -/
theorem admitted_intern_mismatch_three_parent_suffix {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=209) (different : st.flags.zero=false)
    (stack : st.regs .sp=original.regs .sp-2)
    (upper : (st.regs .sp).toNat+1<32768)
    (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+3 ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) 3 st (internMismatchPrep3 auxiliary st) world world [] ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining (internMismatchPrep3 auxiliary st) out world after events ∧
      InternMismatchPrepPost st (internMismatchPrep3 auxiliary st) ∧ Compatible (internMismatchPrep3 auxiliary st) world := by
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(st.regs .sp).toNat := by omega
  obtain ⟨firstAuxiliary,remaining1,equal1,frame1,tail1⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .matchBranch entry) active run
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining1 (internMismatchPrep1 st) out world after events at tail1
  have firstMemory : (internMismatchPrep1 st).memory=st.memory := by intern_mismatch_prep_simp
  have firstSegments : (internMismatchPrep1 st).segments=st.segments := by intern_mismatch_prep_simp
  have firstStack : (internMismatchPrep1 st).regs .sp=st.regs .sp := by intern_mismatch_prep_simp
  have firstEntry : (internMismatchPrep1 st).ip=211 := by
    simp [internMismatchPrep1,internMismatchSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,execute,conditionHolds,different,setIp,entry]
  have firstCode : RuntimeCodeLoaded (internMismatchPrep1 st) := by
    unfold RuntimeCodeLoaded
    rw [firstMemory,firstSegments]
    exact code
  have firstActive : ¬(original.regs .sp).toNat<((internMismatchPrep1 st).regs .sp).toNat := by
    rw [firstStack]
    exact active
  obtain ⟨secondAuxiliary,remaining2,equal2,frame2,tail2⟩ :=
    admitted_until_cpu_choices_head (intern_site_step firstCode .decrement firstEntry) firstActive tail1
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining2 (internMismatchPrep2 st) out world after events at tail2
  have secondMemory : (internMismatchPrep2 st).memory=st.memory := by intern_mismatch_prep_simp
  have secondSegments : (internMismatchPrep2 st).segments=st.segments := by intern_mismatch_prep_simp
  have secondStack : (internMismatchPrep2 st).regs .sp=st.regs .sp := by intern_mismatch_prep_simp
  have secondEntry : (internMismatchPrep2 st).ip=212 := by
    change (internMismatchPrep1 st).ip+1=212
    rw [firstEntry]
    rfl
  have secondCode : RuntimeCodeLoaded (internMismatchPrep2 st) := by
    unfold RuntimeCodeLoaded
    rw [secondMemory,secondSegments]
    exact code
  have secondActive : ¬(original.regs .sp).toNat<((internMismatchPrep2 st).regs .sp).toNat := by
    rw [secondStack]
    exact active
  obtain ⟨auxiliary,remaining3,equal3,frame3,tail3⟩ :=
    admitted_until_cpu_choices_head (intern_site_step secondCode .clear secondEntry) secondActive tail2
  change AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining3 (internMismatchPrep3 auxiliary st) out world after events at tail3
  change OutsideInterpreterWriteFrame st (internMismatchPrep1 st) at frame1
  change OutsideInterpreterWriteFrame (internMismatchPrep1 st) (internMismatchPrep2 st) at frame2
  change OutsideInterpreterWriteFrame (internMismatchPrep2 st) (internMismatchPrep3 auxiliary st) at frame3
  have first : RuntimeCore.Step st (internMismatchPrep1 st) :=
    ⟨firstAuxiliary,intern_site_step code .matchBranch entry firstAuxiliary⟩
  have second : RuntimeCore.Step (internMismatchPrep1 st) (internMismatchPrep2 st) :=
    ⟨secondAuxiliary,intern_site_step firstCode .decrement firstEntry secondAuxiliary⟩
  have third : RuntimeCore.Step (internMismatchPrep2 st) (internMismatchPrep3 auxiliary st) :=
    ⟨auxiliary,intern_site_step secondCode .clear secondEntry auxiliary⟩
  have observedPrefix : AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) 3 st (internMismatchPrep3 auxiliary st) world world [] :=
    .cpu active first frame1 (.cpu firstActive second frame2 (.cpu secondActive third frame3 (.zero _ world)))
  exact ⟨auxiliary,remaining3,by omega,observedPrefix,tail3,intern_mismatch_prep_post entry different auxiliary,
    transport.cpu (transport.cpu (transport.cpu initial first frame1) second frame2) third frame3⟩

end SectorLisp.X86.FirmwareAdmittedInternMismatchObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternMismatchObservedDraft.admitted_intern_mismatch_three_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternMatchedSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternCompareObservedDraft FirmwareAdmittedInternFoundObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host requires the exact compare111
and found109 draft namespaces plus the real InternMatchReturn module. The
logical equal spellings derive ZF; all full-post calibration is forward from
the already constructed SAME parent trace, never a raw-to-admission inverse. -/
theorem admitted_intern_matching_name_parent_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count scratch symbol : Nat} {name : List Byte}
    {world after : BiosWorld} {events : List BiosEvent}
    (token : ScratchTokenRep before scratch name) (candidate : SymbolName before symbol name)
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (candidateWord : before.regs .ax=BitVec.ofNat 16 symbol)
    (savedScratch : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (es : before.segments .es=before.segments .ds)
    (counter : before.regs .cx=BitVec.ofNat 16 (name.length+1))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before)
    (entry : before.ip=207) (stack : before.regs .sp=original.regs .sp-2)
    (upper : (before.regs .sp).toNat+3<32768)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    count=4 ∧ InternMatchedReturnPost before out scratch symbol (name.length+1) ∧
      world=after ∧ events=[] ∧ RuntimeCodeLoaded out ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        4 before out world world [] ∧ Compatible out after := by
  have compareUpper : (before.regs .sp).toNat+1<32768 := by omega
  obtain ⟨remaining,cost,actualPrefix,tail,loaded,target,memory,segments,sp,compatible⟩ :=
    admitted_intern_compare_two_parent_suffix transport code entry stack compareUpper initial run
  obtain ⟨compared,existsRun,existsBios,comparePost,all⟩ :=
    intern_token_compare_execution token candidate source destination es counter forward code entry world
  have firstTrace : FullCore.Steps 1 before (FullCore.execute .repeCmpsb 2 before) :=
    .succ (FullCore.runtime_string_site code .internCompare entry) (.zero _)
  have same := ArchitectureCore.full_trace_exact firstTrace existsRun
  rw [same] at comparePost
  have foundEntry : (actualInternCompareBranch before).ip=221 := by
    simpa only [comparePost.equal,if_true] using target
  have foundStack : (actualInternCompareBranch before).regs .sp=original.regs .sp-2 := sp.trans stack
  have foundUpper : ((actualInternCompareBranch before).regs .sp).toNat+3<32768 := by
    rw [sp]
    exact upper
  obtain ⟨lastCount,lastState,worldEq,eventEq,returnedCode,returnedPost,lastPrefix,lastCompatible⟩ :=
    admitted_intern_found_two_parent_return transport loaded foundEntry foundStack foundUpper compatible tail
  have countFour : count=4 := by omega
  obtain ⟨ignored,fullExists,fullBios,fullPost,allFull⟩ :=
    intern_matching_name_return_execution token candidate source destination candidateWord savedScratch es counter forward code entry world
  have actual := admitted_until_actual_models run
  obtain ⟨actualBios,actualPost⟩ := allFull out (by simpa only [countFour] using actual.2)
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      4 before out world world [] := by
    simpa only [List.nil_append] using actualPrefix.append_prefix lastPrefix
  exact ⟨countFour,actualPost,worldEq,eventEq,returnedCode,wholePrefix,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedInternMatchedSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternMatchedSemanticDraft.admitted_intern_matching_name_parent_return


namespace SectorLisp.X86.FirmwareAdmittedInternScanNextObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedInternScanObservedDraft FirmwareAdmittedInternJumpObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host requires the exact scan148
and nativeJump59 drafts, and the real InternScanNextCallerPrefix post type.
This consumes only the same actual parent suffix and the finite byte input. -/
theorem admitted_intern_candidate_scan_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) (length : Nat) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (upper : (st.regs .sp).toNat+1<32768) (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+1+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) (2*(length+1)+1) st next world world [] ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining next out world after events ∧
      InternCandidateScanPost st next length ∧ Compatible next world := by
  obtain ⟨scanned,scanRemaining,scanCost,scanPrefix,scanTail,scanPost,scanCompatible⟩ :=
    admitted_intern_nul_scan_parent_suffix transport length bytes code entry forward zero stack upper initial run
  have scanCode : RuntimeCodeLoaded scanned := by
    unfold RuntimeCodeLoaded
    rw [scanPost.memory,scanPost.segments]
    exact code
  have scanStack : scanned.regs .sp=original.regs .sp-2 :=
    (scanPost.registers .sp (by decide)).trans stack
  have scanUpper : (scanned.regs .sp).toNat+1<32768 := by
    rw [scanPost.registers .sp (by decide)]
    exact upper
  obtain ⟨remaining,jumpCost,jumpPrefix,tail,loaded,target,registers,memory,segments,flags,compatible⟩ :=
    admitted_intern_jump_one_parent_suffix transport scanCode scanPost.entry scanStack scanUpper scanCompatible scanTail
  have post : InternCandidateScanPost st (internCandidateJump scanned) length := by
    refine ⟨target,(congrFun registers .di).trans scanPost.destination,
      (congrArg (fun flags => flags.zero) flags).trans scanPost.zero,?_,
      memory.trans scanPost.memory,segments.trans scanPost.segments,
      (congrArg (fun flags => flags.direction) flags).trans scanPost.direction,
      (congrArg (fun flags => flags.interrupt) flags).trans scanPost.interrupt,
      (congrArg (fun flags => flags.trap) flags).trans scanPost.trap⟩
    intro reg notDi
    exact (congrFun registers reg).trans (scanPost.registers reg notDi)
  refine ⟨internCandidateJump scanned,remaining,by omega,?_,tail,post,compatible⟩
  simpa only [List.nil_append] using scanPrefix.append_prefix jumpPrefix

end SectorLisp.X86.FirmwareAdmittedInternScanNextObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternScanNextObservedDraft.admitted_intern_candidate_scan_parent_suffix


namespace SectorLisp.X86.FirmwareAdmittedInternSkipSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedInternMismatchObservedDraft
open FirmwareAdmittedInternScanNextObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host needs real common343,
InternCandidateSkipCallerPrefix's semantic/types and exact mismatch81/scanNext45
sources. Unequal represented spellings derive the real first mismatch and
remaining NUL bytes; no machine success, scan result or chosen endpoint is input. -/
private theorem actual_skip_cursor_decrement (offset : Nat) (bound : offset+1<65536) :
    BitVec.ofNat 16 (offset+1)-1=BitVec.ofNat 16 offset := by
  change BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1=BitVec.ofNat 16 offset
  apply BitVec.eq_of_toNat_eq
  have decrement := word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1
    (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

theorem admitted_intern_candidate_skip_parent_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (es : st.segments .es=st.segments .ds) (namesDifferent : tokenName≠candidateName)
    (lengthBound : tokenName.length+1<65536)
    (counter : st.regs .cx=BitVec.ofNat 16 (tokenName.length+1))
    (forward : st.flags.direction=false) (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (stack : st.regs .sp=original.regs .sp-2)
    (upper : (st.regs .sp).toNat+1<32768) (initial : Compatible st world)
    (run : AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) count st out world after events) :
    ∃ (matchedBytes : Nat) (next : State) (remaining : Nat),
      matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=5+2*(candidateName.length-matchedBytes+1)+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) (5+2*(candidateName.length-matchedBytes+1)) st next world world [] ∧
      AdmittedBiosUntil Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) remaining next out world after events ∧
      InternCandidateSkipPost st next (symbol+candidateName.length+1) ∧ Compatible next world := by
  let compared := FullCore.execute .repeCmpsb 2 st
  have two : (2 : Word).toNat=2 := by decide
  have number := congrArg BitVec.toNat stack
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,two] at number
  have active : ¬(original.regs .sp).toNat<(st.regs .sp).toNat := by omega
  obtain ⟨compareAux,compareRemaining,compareCost,compareFrame,compareTail⟩ :=
    admitted_until_cpu_choices_head (intern_site_step code .compareName entry) active run
  change OutsideInterpreterWriteFrame st compared at compareFrame
  change AdmittedBiosUntil Protected
    (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
    compareRemaining compared out world after events at compareTail
  have first : RuntimeCore.Step st compared := ⟨compareAux,intern_site_step code .compareName entry compareAux⟩
  have firstSteps : RuntimeCore.Steps 1 st compared := .succ first (.zero _)
  have comparePrefix : AdmittedBiosPrefix Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      1 st compared world world [] := .cpu active first compareFrame (.zero _ _)
  have compareEntry : compared.ip=209 := by
    change st.ip+2=209
    rw [entry]
    rfl
  have compareStack : compared.regs .sp=st.regs .sp :=
    intern_repe_register_frame (st.regs .cx).toNat st .sp (by decide) (by decide) (by decide)
  have compareMemory : compared.memory=st.memory := (repeCmpsbLoop_frame (st.regs .cx).toNat st).1
  have compareSegments : compared.segments=st.segments := (repeCmpsbLoop_frame (st.regs .cx).toNat st).2.1
  have compareCompatible := transport.cpu initial first compareFrame
  obtain ⟨matchedBytes,ignored,prefixBound,cursorBound,existsRun,existsBios,existsPost,all⟩ :=
    intern_token_mismatch_execution token candidate source destination es namesDifferent lengthBound counter forward code entry world
  obtain ⟨prefixBios,comparePost⟩ := all compared (ArchitectureCore.base_steps_lift firstSteps)
  have compareCode : RuntimeCodeLoaded compared := by
    unfold RuntimeCodeLoaded
    rw [compareMemory,compareSegments]
    exact code
  have compareUpper : (compared.regs .sp).toNat+1<32768 := by
    rw [compareStack]
    exact upper
  obtain ⟨auxiliary,prepRemaining,prepCost,prepPrefix,prepTail,prepPost,prepCompatible⟩ :=
    admitted_intern_mismatch_three_parent_suffix transport compareCode compareEntry comparePost.different
      (compareStack.trans stack) compareUpper compareCompatible compareTail
  let prepared := internMismatchPrep3 auxiliary compared
  have preparedMemory : prepared.memory=st.memory := prepPost.memory.trans comparePost.memory
  have preparedSegments : prepared.segments=st.segments := prepPost.segments.trans comparePost.segments
  have represented : SymbolName prepared symbol candidateName := by
    apply symbolName_frame candidate
    intro i inside
    rw [preparedMemory,preparedSegments]
  have preparedCode : RuntimeCodeLoaded prepared := by
    unfold RuntimeCodeLoaded
    rw [preparedMemory,preparedSegments]
    exact code
  have preparedEs : prepared.segments .es=prepared.segments .ds := by rw [preparedSegments]; exact es
  have preparedDestination : prepared.regs .di=BitVec.ofNat 16 (symbol+matchedBytes) := by
    rw [prepPost.destination,comparePost.destination,destination,BitVec.ofNat_add_ofNat]
    have bound : symbol+matchedBytes+1<65536 := by have nameBound := candidate.bound; omega
    simpa only [Nat.add_assoc] using actual_skip_cursor_decrement (symbol+matchedBytes) bound
  have preparedForward : prepared.flags.direction=false := prepPost.direction.trans (comparePost.direction.trans forward)
  have preparedStack : prepared.regs .sp=original.regs .sp-2 :=
    (prepPost.registers .sp (by decide) (by decide)).trans (compareStack.trans stack)
  have preparedUpper : (prepared.regs .sp).toNat+1<32768 := by
    rw [prepPost.registers .sp (by decide) (by decide),compareStack]
    exact upper
  have bytes := symbol_name_nul_scan_suffix represented cursorBound preparedDestination preparedEs
  obtain ⟨next,remaining,scanCost,scanPrefix,tail,scanPost,compatible⟩ :=
    admitted_intern_candidate_scan_parent_suffix transport (candidateName.length-matchedBytes) bytes preparedCode prepPost.entry
      preparedForward prepPost.accumulator preparedStack preparedUpper prepCompatible prepTail
  have nextDestination : next.regs .di=BitVec.ofNat 16 (symbol+candidateName.length+1) := by
    rw [scanPost.destination,preparedDestination,BitVec.ofNat_add_ofNat]
    congr 1
    omega
  have post : InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
    refine ⟨scanPost.entry,nextDestination,?_,?_,scanPost.memory.trans preparedMemory,
      scanPost.segments.trans preparedSegments,
      scanPost.direction.trans (prepPost.direction.trans comparePost.direction),
      scanPost.interrupt.trans (prepPost.interrupt.trans comparePost.interrupt),
      scanPost.trap.trans (prepPost.trap.trans comparePost.trap)⟩
    · exact (scanPost.registers .ax (by decide)).trans prepPost.ax
    · intro reg notDi notAx notSi notCx
      exact (scanPost.registers reg notDi).trans ((prepPost.registers reg notDi notAx).trans
        (intern_repe_register_frame (st.regs .cx).toNat st reg notSi notDi notCx))
  have firstPrefix : AdmittedBiosPrefix Protected (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat) 4 st prepared world world [] := by
    simpa only [List.nil_append] using comparePrefix.append_prefix prepPrefix
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,tail,post,compatible⟩
  have cost : 5+2*(candidateName.length-matchedBytes+1)=4+(2*(candidateName.length-matchedBytes+1)+1) := by omega
  rw [cost]
  simpa only [List.nil_append] using firstPrefix.append_prefix scanPrefix

end SectorLisp.X86.FirmwareAdmittedInternSkipSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedInternSkipSemanticDraft.admitted_intern_candidate_skip_parent_suffix
