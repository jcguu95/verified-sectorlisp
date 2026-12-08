import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.GetObjectAtomForward
import SectorLisp.X86.GetObjectAtomSegmentedBackward
import SectorLisp.X86.GetObjectCallerTokenBranch
import SectorLisp.X86.GetObjectScanEvents
import SectorLisp.X86.GetObjectTokenAtomBridge
import SectorLisp.X86.GetObjectTokenAtomCallerReturn
import SectorLisp.X86.GetObjectTokenBranchBackward
import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternCandidate
import SectorLisp.X86.InternCandidateCallerCases
import SectorLisp.X86.InternCandidateCompareResources
import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternCandidatePreludeCallerPrefix
import SectorLisp.X86.InternCandidateReload
import SectorLisp.X86.InternCandidateReloadCallerPrefix
import SectorLisp.X86.InternCandidateSkip
import SectorLisp.X86.InternCandidateSkipCallerPrefix
import SectorLisp.X86.InternCompareCallerHead
import SectorLisp.X86.InternCopyCallerReturn
import SectorLisp.X86.InternEntryCallerPrefix
import SectorLisp.X86.InternFoundCallerReturn
import SectorLisp.X86.InternFoundProcedure
import SectorLisp.X86.InternMatchCallerReturn
import SectorLisp.X86.InternMatchReturn
import SectorLisp.X86.InternMismatchCallerPrefix
import SectorLisp.X86.InternMismatchPrelude
import SectorLisp.X86.InternMissingCopyCallerPrefix
import SectorLisp.X86.InternMissingSearch
import SectorLisp.X86.InternNewNameCallerReturn
import SectorLisp.X86.InternNewNameProcedure
import SectorLisp.X86.InternOrderedSearchCallerReturn
import SectorLisp.X86.InternPreparation
import SectorLisp.X86.InternPreparationCallerPrefix
import SectorLisp.X86.InternPreparationRep
import SectorLisp.X86.InternProcedure
import SectorLisp.X86.InternProcedureCallerReturn
import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternScanCallerPrefix
import SectorLisp.X86.InternScanLoop
import SectorLisp.X86.InternScanNextCallerPrefix
import SectorLisp.X86.InternScanSuffix
import SectorLisp.X86.InternSearchFrames
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.InternUntilHeads
import SectorLisp.X86.ReaderAtomAppendResources
import SectorLisp.X86.RuntimeReadFirstReturnRefinement
import SectorLisp.X86.GetObjectReaderWholePrefix
import SectorLisp.X86.InternReaderSpareExecution
import SectorLisp.X86.ReaderCallSpareBytes
import SectorLisp.X86.ReaderInternBoundaryReturn
import SectorLisp.X86.ReaderStrictObjectPrefix

/- New actual generic caller-boundary providers for Intern and non-opening READ.
The original exact-boundary modules remain immutable. The full reader/List
mutual proof, evaluator/GC and fixed-binary refinement remain open; compiler
validation belongs to the owner, including the current r320 READ entry repair. -/
namespace SectorLisp.X86
open AssemblyConcrete
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- A saved, non-wrapping SP supplies a guard family for memory-free Intern
heads. This is an operational predicate resource, not a completed trace. -/
theorem reader_intern_saved_stack_frame {halt : State → Prop} {original st : State}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (stack : st.regs .sp=original.regs .sp-2) :
    ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current := by
  intro current same
  exact reader_caller_boundary_saved_active boundary covered (same.trans stack)

/-- Reanchor the same boundary at an actual unchanged-SP frame. -/
theorem reader_intern_boundary_reanchor {halt : State → Prop} {original current : State}
    (boundary : ReaderCallerBoundary original halt) (stack : current.regs .sp=original.regs .sp) :
    ReaderCallerBoundary current halt := by
  refine ⟨?_,?_⟩
  · intro out below
    apply boundary.active out
    simpa only [stack] using below
  · intro out returned
    apply boundary.stopped out
    simpa only [stack] using returned
-- Actual generic-boundary layer: InternPreparationCallerPrefix
theorem intern_preparation_boundary_prefix {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=190)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+4 ∧
      BiosExecutionPrefix (halt) 4 st (internPreparation4 auxiliary st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internPreparation4 auxiliary st) out world after events ∧
      InternPreparationPost st (internPreparation4 auxiliary st) := by
  obtain ⟨auxiliary1,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .lengthStart entry (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining1 (internPreparation1 st) out world after events at tail1
  have code1 : RuntimeCodeLoaded (internPreparation1 st) := code
  have entry1 : (internPreparation1 st).ip=192 := by
    change st.ip+2=192
    rw [entry]
    rfl
  have stack1 : (internPreparation1 st).regs .sp=st.regs .sp := rfl
  have active1 : ¬halt (internPreparation1 st) := by
    exact activeFrame _ (stack1)
  obtain ⟨auxiliary2,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head code1 .subtractStart entry1 (reader_boundary_until_nonempty active1 tail1) tail1
  change BiosExecutionUntil (halt) remaining2 (internPreparation2 st) out world after events at tail2
  have code2 : RuntimeCodeLoaded (internPreparation2 st) := code
  have entry2 : (internPreparation2 st).ip=194 := by
    change (internPreparation1 st).ip+2=194
    rw [entry1]
    rfl
  have stack2 : (internPreparation2 st).regs .sp=st.regs .sp := rfl
  have active2 : ¬halt (internPreparation2 st) := by
    exact activeFrame _ (stack2)
  obtain ⟨auxiliary3,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head code2 .includeNul entry2 (reader_boundary_until_nonempty active2 tail2) tail2
  change BiosExecutionUntil (halt) remaining3 (internPreparation3 st) out world after events at tail3
  have code3 : RuntimeCodeLoaded (internPreparation3 st) := code
  have entry3 : (internPreparation3 st).ip=195 := by
    change (internPreparation2 st).ip+1=195
    rw [entry2]
    rfl
  have stack3 : (internPreparation3 st).regs .sp=st.regs .sp := rfl
  have active3 : ¬halt (internPreparation3 st) := by
    exact activeFrame _ (stack3)
  obtain ⟨auxiliary,remaining4,equal4,guard4,tail4⟩ :=
    intern_until_cpu_head code3 .resetCandidate entry3 (reader_boundary_until_nonempty active3 tail3) tail3
  change BiosExecutionUntil (halt) remaining4 (internPreparation4 auxiliary st) out world after events at tail4
  have step1 : RuntimeCore.Step st (internPreparation1 st) :=
    ⟨auxiliary1,intern_site_step code .lengthStart entry auxiliary1⟩
  have step2 : RuntimeCore.Step (internPreparation1 st) (internPreparation2 st) :=
    ⟨auxiliary2,intern_site_step code1 .subtractStart entry1 auxiliary2⟩
  have step3 : RuntimeCore.Step (internPreparation2 st) (internPreparation3 st) :=
    ⟨auxiliary3,intern_site_step code2 .includeNul entry2 auxiliary3⟩
  have step4 : RuntimeCore.Step (internPreparation3 st) (internPreparation4 auxiliary st) :=
    ⟨auxiliary,intern_site_step code3 .resetCandidate entry3 auxiliary⟩
  have observedPrefix : BiosExecutionPrefix (halt) 4 st (internPreparation4 auxiliary st) world world [] :=
    .cpu active step1 (.cpu active1 step2 (.cpu active2 step3 (.cpu active3 step4 (.zero _ world))))
  exact ⟨auxiliary,remaining4,by omega,observedPrefix,tail4,intern_preparation_post entry auxiliary⟩


-- Actual generic-boundary layer: InternCandidateReloadCallerPrefix
theorem intern_candidate_reload_boundary_prefix {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+2 ∧
      BiosExecutionPrefix (halt) 2 st (internCandidateReload2 st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internCandidateReload2 st) out world after events ∧
      RuntimeCodeLoaded (internCandidateReload2 st) ∧ InternCandidateReloadPost st (internCandidateReload2 st) := by
  have active := reader_caller_boundary_saved_active boundary (by omega) stack
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .reload entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining (internCandidateReload1 st) out world after events at tail
  have nextCode : RuntimeCodeLoaded (internCandidateReload1 st) := code
  have nextEntry : (internCandidateReload1 st).ip=198 := by
    change st.ip+1=198
    rw [entry]
    rfl
  have nextStack : (internCandidateReload1 st).regs .sp=original.regs .sp := by
    change st.regs .sp+2=original.regs .sp
    rw [stack]
    exact intern_saved_stack_pop _
  have nextActive := reader_caller_boundary_same_active boundary nextStack
  obtain ⟨secondAuxiliary,rest,secondEqual,secondGuard,secondTail⟩ :=
    intern_until_cpu_head nextCode .resave nextEntry (reader_boundary_until_nonempty nextActive tail) tail
  change BiosExecutionUntil (halt) rest (internCandidateReload2 st) out world after events at secondTail
  have first : RuntimeCore.Step st (internCandidateReload1 st) :=
    ⟨auxiliary,intern_site_step code .reload entry auxiliary⟩
  have second : RuntimeCore.Step (internCandidateReload1 st) (internCandidateReload2 st) :=
    ⟨secondAuxiliary,intern_site_step nextCode .resave nextEntry secondAuxiliary⟩
  have observedPrefix : BiosExecutionPrefix (halt) 2 st (internCandidateReload2 st) world world [] :=
    .cpu active first (.cpu nextActive second (.zero _ world))
  obtain ⟨ignored,existsRun,existsBios,existsCode,existsPost,all⟩ := intern_candidate_reload_execution code entry world
  obtain ⟨prefixBios,restoredCode,restoredPost⟩ := all (internCandidateReload2 st) (bios_prefix_steps observedPrefix)
  exact ⟨rest,by omega,observedPrefix,secondTail,restoredCode,restoredPost⟩


-- Actual generic-boundary layer: InternCandidatePreludeCallerPrefix
theorem intern_candidate_tail_boundary_prefix {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=199) (zero : readByteReg st .bh=0)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+4 ∧
      BiosExecutionPrefix (halt) 4 st (internCandidateTail4 st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internCandidateTail4 st) out world after events ∧
      InternCandidateTailPost st (internCandidateTail4 st) := by
  obtain ⟨auxiliary1,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .count entry (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining1 (internCandidateTail1 st) out world after events at tail1
  have code1 : RuntimeCodeLoaded (internCandidateTail1 st) := code
  have entry1 : (internCandidateTail1 st).ip=201 := by
    change st.ip+2=201
    rw [entry]
    rfl
  have stack1 : (internCandidateTail1 st).regs .sp=st.regs .sp := rfl
  have active1 : ¬halt (internCandidateTail1 st) := by
    exact activeFrame _ (stack1)
  obtain ⟨auxiliary2,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head code1 .candidate entry1 (reader_boundary_until_nonempty active1 tail1) tail1
  change BiosExecutionUntil (halt) remaining2 (internCandidateTail2 st) out world after events at tail2
  have code2 : RuntimeCodeLoaded (internCandidateTail2 st) := code
  have entry2 : (internCandidateTail2 st).ip=203 := by
    change (internCandidateTail1 st).ip+2=203
    rw [entry1]
    rfl
  have stack2 : (internCandidateTail2 st).regs .sp=st.regs .sp := rfl
  have active2 : ¬halt (internCandidateTail2 st) := by
    exact activeFrame _ (stack2)
  obtain ⟨auxiliary3,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head code2 .compareEmpty entry2 (reader_boundary_until_nonempty active2 tail2) tail2
  change BiosExecutionUntil (halt) remaining3 (internCandidateTail3 st) out world after events at tail3
  have code3 : RuntimeCodeLoaded (internCandidateTail3 st) := code
  have entry3 : (internCandidateTail3 st).ip=205 := by
    change (internCandidateTail2 st).ip+2=205
    rw [entry2]
    rfl
  have stack3 : (internCandidateTail3 st).regs .sp=st.regs .sp := rfl
  have active3 : ¬halt (internCandidateTail3 st) := by
    exact activeFrame _ (stack3)
  obtain ⟨auxiliary4,remaining4,equal4,guard4,tail4⟩ :=
    intern_until_cpu_head code3 .emptyBranch entry3 (reader_boundary_until_nonempty active3 tail3) tail3
  change BiosExecutionUntil (halt) remaining4 (internCandidateTail4 st) out world after events at tail4
  have first : RuntimeCore.Step st (internCandidateTail1 st) :=
    ⟨auxiliary1,intern_site_step code .count entry auxiliary1⟩
  have second : RuntimeCore.Step (internCandidateTail1 st) (internCandidateTail2 st) :=
    ⟨auxiliary2,intern_site_step code1 .candidate entry1 auxiliary2⟩
  have third : RuntimeCore.Step (internCandidateTail2 st) (internCandidateTail3 st) :=
    ⟨auxiliary3,intern_site_step code2 .compareEmpty entry2 auxiliary3⟩
  have fourth : RuntimeCore.Step (internCandidateTail3 st) (internCandidateTail4 st) :=
    ⟨auxiliary4,intern_site_step code3 .emptyBranch entry3 auxiliary4⟩
  have observedPrefix : BiosExecutionPrefix (halt) 4 st (internCandidateTail4 st) world world [] :=
    .cpu active first (.cpu active1 second (.cpu active2 third (.cpu active3 fourth (.zero _ world))))
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_candidate_tail_execution code entry zero world
  obtain ⟨prefixBios,post⟩ := all (internCandidateTail4 st) (bios_prefix_steps observedPrefix)
  exact ⟨remaining4,by omega,observedPrefix,tail4,post⟩

/-- All six actual setup instructions are cut from the same arbitrary
finite Intern first-return execution. Saved token, count, candidate address,
SP/memory frames and the actual empty-versus-compare branch are derived;
no selected setup budget or successful machine post is an input premise. -/

-- Actual generic-boundary layer: InternCandidatePreludeCallerPrefix
theorem intern_candidate_prelude_boundary_prefix {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+6 ∧
      BiosExecutionPrefix (halt) 6 st
        (internCandidateTail4 (internCandidateReload2 st)) world world [] ∧
      BiosExecutionUntil (halt) remaining
        (internCandidateTail4 (internCandidateReload2 st)) out world after events ∧
      InternCandidatePreludePost st (internCandidateTail4 (internCandidateReload2 st)) := by
  obtain ⟨reloadRemaining,reloadCost,reloadPrefix,reloadTail,reloadCode,reloadPost⟩ :=
    intern_candidate_reload_boundary_prefix boundary (by omega) code entry stack run
  have reloadZero : readByteReg (internCandidateReload2 st) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [reloadPost.registers .bx (by decide)]
    exact zero
  have reloadStack : (internCandidateReload2 st).regs .sp=original.regs .sp-2 := reloadPost.stack.trans stack
  obtain ⟨remaining,tailCost,tailPrefix,tailRun,tailPost⟩ :=
    intern_candidate_tail_boundary_prefix (reader_intern_saved_stack_frame boundary covered reloadStack) reloadCode reloadPost.entry reloadZero
      (reader_caller_boundary_saved_active boundary (by omega) reloadStack) reloadTail
  have observedPrefix : BiosExecutionPrefix (halt) 6 st
      (internCandidateTail4 (internCandidateReload2 st)) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append reloadPrefix tailPrefix
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_candidate_prelude_execution code entry zero world
  obtain ⟨prefixBios,post⟩ := all (internCandidateTail4 (internCandidateReload2 st)) (bios_prefix_steps observedPrefix)
  exact ⟨remaining,by omega,observedPrefix,tailRun,post⟩


-- Actual generic-boundary layer: InternCompareCallerHead
theorem intern_compare_boundary_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (halt) 1 st
        (FullCore.execute .repeCmpsb 2 st) world world [] ∧
      BiosExecutionUntil (halt) remaining
        (FullCore.execute .repeCmpsb 2 st) out world after events ∧
      (FullCore.execute .repeCmpsb 2 st).ip=209 ∧
      (FullCore.execute .repeCmpsb 2 st).regs .sp=st.regs .sp ∧
      (FullCore.execute .repeCmpsb 2 st).memory=st.memory ∧
      (FullCore.execute .repeCmpsb 2 st).segments=st.segments := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .compareName entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining
    (FullCore.execute .repeCmpsb 2 st) out world after events at tail
  have actual : RuntimeCore.Step st (FullCore.execute .repeCmpsb 2 st) :=
    ⟨auxiliary,intern_site_step code .compareName entry auxiliary⟩
  have nextEntry : (FullCore.execute .repeCmpsb 2 st).ip=209 := by
    change st.ip+2=209
    rw [entry]
    rfl
  have nextStack : (FullCore.execute .repeCmpsb 2 st).regs .sp=st.regs .sp :=
    intern_repe_register_frame (st.regs .cx).toNat st .sp (by decide) (by decide) (by decide)
  have frame := repeCmpsbLoop_frame (st.regs .cx).toNat st
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,nextEntry,nextStack,frame.1,frame.2.1⟩


-- Actual generic-boundary layer: InternMismatchCallerPrefix
theorem intern_mismatch_boundary_prefix {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=209) (different : st.flags.zero=false)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+3 ∧
      BiosExecutionPrefix (halt) 3 st (internMismatchPrep3 auxiliary st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internMismatchPrep3 auxiliary st) out world after events ∧
      InternMismatchPrepPost st (internMismatchPrep3 auxiliary st) := by
  obtain ⟨firstAuxiliary,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .matchBranch entry (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining1 (internMismatchPrep1 st) out world after events at tail1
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
  have firstActive : ¬halt (internMismatchPrep1 st) := by
    exact activeFrame _ (firstStack)
  obtain ⟨secondAuxiliary,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head firstCode .decrement firstEntry (reader_boundary_until_nonempty firstActive tail1) tail1
  change BiosExecutionUntil (halt) remaining2 (internMismatchPrep2 st) out world after events at tail2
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
  have secondActive : ¬halt (internMismatchPrep2 st) := by
    exact activeFrame _ (secondStack)
  obtain ⟨auxiliary,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head secondCode .clear secondEntry (reader_boundary_until_nonempty secondActive tail2) tail2
  change BiosExecutionUntil (halt) remaining3 (internMismatchPrep3 auxiliary st) out world after events at tail3
  have first : RuntimeCore.Step st (internMismatchPrep1 st) :=
    ⟨firstAuxiliary,intern_site_step code .matchBranch entry firstAuxiliary⟩
  have second : RuntimeCore.Step (internMismatchPrep1 st) (internMismatchPrep2 st) :=
    ⟨secondAuxiliary,intern_site_step firstCode .decrement firstEntry secondAuxiliary⟩
  have third : RuntimeCore.Step (internMismatchPrep2 st) (internMismatchPrep3 auxiliary st) :=
    ⟨auxiliary,intern_site_step secondCode .clear secondEntry auxiliary⟩
  have observedPrefix : BiosExecutionPrefix (halt) 3 st (internMismatchPrep3 auxiliary st) world world [] :=
    .cpu active first (.cpu firstActive second (.cpu secondActive third (.zero _ world)))
  exact ⟨auxiliary,remaining3,by omega,observedPrefix,tail3,intern_mismatch_prep_post entry different auxiliary⟩


-- Actual generic-boundary layer: InternScanCallerPrefix
theorem intern_scan_boundary_step {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+2 ∧
      BiosExecutionPrefix (halt) 2 st (internScan2 st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internScan2 st) out world after events ∧
      InternScanStepPost st (internScan2 st) := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .scan entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining (internScan1 st) out world after events at tail
  have nextCode : RuntimeCodeLoaded (internScan1 st) := code
  have nextEntry : (internScan1 st).ip=215 := by
    change st.ip+1=215
    rw [entry]
    rfl
  have nextStack : (internScan1 st).regs .sp=st.regs .sp := rfl
  have nextActive : ¬halt (internScan1 st) := by
    exact activeFrame _ (nextStack)
  obtain ⟨secondAuxiliary,rest,secondEqual,secondGuard,secondTail⟩ :=
    intern_until_cpu_head nextCode .scanBranch nextEntry (reader_boundary_until_nonempty nextActive tail) tail
  change BiosExecutionUntil (halt) rest (internScan2 st) out world after events at secondTail
  have first : RuntimeCore.Step st (internScan1 st) :=
    ⟨auxiliary,intern_site_step code .scan entry auxiliary⟩
  have second : RuntimeCore.Step (internScan1 st) (internScan2 st) :=
    ⟨secondAuxiliary,intern_site_step nextCode .scanBranch nextEntry secondAuxiliary⟩
  have observedPrefix : BiosExecutionPrefix (halt) 2 st (internScan2 st) world world [] :=
    .cpu active first (.cpu nextActive second (.zero _ world))
  exact ⟨rest,by omega,observedPrefix,secondTail,(intern_scan_step_execution code entry forward zero world).2.2.1⟩


-- Actual supporting frame: InternScanCallerPrefix
private theorem reader_strict_caller_scan_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1)=(base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1)=BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i)=_
  rw [BitVec.add_assoc]


-- Actual supporting frame: InternScanCallerPrefix
private theorem reader_strict_caller_scan_bytes_tail {before next : State} {length : Nat}
    (bytes : NulScanBytes before (length+1)) (post : InternScanStepPost before next) :
    NulScanBytes next length := by
  constructor
  · intro i inside
    rw [post.memory,post.segments,post.destination,← reader_strict_caller_scan_word_succ]
    exact bytes.body (i+1) (by omega)
  · rw [post.memory,post.segments,post.destination,← reader_strict_caller_scan_word_succ]
    exact bytes.terminal


-- Actual supporting frame: InternScanCallerPrefix
private theorem reader_strict_caller_scan_compose {before next out : State} {length : Nat}
    (first : InternScanStepPost before next) (tail : InternScanLoopPost next out length) :
    InternScanLoopPost before out (length+1) := by
  refine ⟨tail.entry,?_,tail.zero,?_,tail.memory.trans first.memory,
    tail.segments.trans first.segments,tail.direction.trans first.direction,
    tail.interrupt.trans first.interrupt,tail.trap.trans first.trap⟩
  · rw [tail.destination,first.destination,← reader_strict_caller_scan_word_succ]
  · intro reg apart
    exact (tail.registers reg apart).trans (first.registers reg apart)

/-- Split the first-NUL scan prefix out of an arbitrary whole Intern
first-return execution. The prefix is extracted from the actual execution,
with caller-depth guards; its remaining return tail and events are retained.
No first-stop217 execution or chosen successful Intern result is a premise. -/

-- Actual generic-boundary layer: InternScanCallerPrefix
theorem intern_nul_scan_boundary_prefix {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (length : Nat)
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+remaining ∧
      BiosExecutionPrefix (halt) (2*(length+1)) st next world world [] ∧
      BiosExecutionUntil (halt) remaining next out world after events ∧
      InternScanLoopPost st next length := by
  induction length generalizing count st with
  | zero =>
    have terminal : st.memory (physical (st.segments .es) (st.regs .di))=0 := by
      simpa using bytes.terminal
    obtain ⟨remaining,equal,observedPrefix,tail,post⟩ := intern_scan_boundary_step activeFrame code entry forward zero active run
    have stopped : (internScan2 st).ip=217 := by simpa [terminal] using post.entry
    have result : InternScanLoopPost st (internScan2 st) 0 :=
      ⟨stopped,post.destination,post.zero.mpr terminal,post.registers,post.memory,
        post.segments,post.direction,post.interrupt,post.trap⟩
    exact ⟨internScan2 st,remaining,by omega,observedPrefix,tail,result⟩
  | succ length ih =>
    have nonzero : st.memory (physical (st.segments .es) (st.regs .di))≠BitVec.ofNat 8 0 := by
      simpa using bytes.body 0 (by omega)
    obtain ⟨remaining,equal,observedPrefix,tail,post⟩ := intern_scan_boundary_step activeFrame code entry forward zero active run
    have nextCode : RuntimeCodeLoaded (internScan2 st) := by
      unfold RuntimeCodeLoaded
      rw [post.memory,post.segments]
      exact code
    have nextEntry : (internScan2 st).ip=214 := by simpa [nonzero] using post.entry
    have nextZero : readByteReg (internScan2 st) .al=0 := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [post.registers .ax (by decide)]
      exact zero
    have nextActive : ¬halt (internScan2 st) := by
      exact activeFrame _ (post.registers .sp (by decide))
    obtain ⟨next,rest,tailCost,tailPrefix,tailRun,tailPost⟩  := ih
      (fun current same => activeFrame current (same.trans (post.registers .sp (by decide))))
      (reader_strict_caller_scan_bytes_tail bytes post) nextCode nextEntry (post.direction.trans forward) nextZero nextActive tail
    refine ⟨next,rest,by omega,?_,tailRun,reader_strict_caller_scan_compose post tailPost⟩
    have cost : 2*(length+1+1)=2+2*(length+1) := by omega
    rw [cost]
    simpa only [List.nil_append] using bios_prefix_append observedPrefix tailPrefix


-- Actual generic-boundary layer: InternScanNextCallerPrefix
theorem intern_candidate_jump_boundary_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (code : RuntimeCodeLoaded st) (entry : st.ip=217)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (halt) 1 st (internCandidateJump st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internCandidateJump st) out world after events ∧
      (internCandidateJump st).ip=197 := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .nextCandidate entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining (internCandidateJump st) out world after events at tail
  have actual : RuntimeCore.Step st (internCandidateJump st) :=
    ⟨auxiliary,intern_site_step code .nextCandidate entry auxiliary⟩
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,
    (intern_candidate_jump_execution code entry world).2.2.1⟩


-- Actual supporting frame: InternScanNextCallerPrefix
private theorem reader_strict_scan_candidate_jump_frame (st : State) (displacement : Word) :
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).regs = st.regs ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).memory = st.memory ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).segments = st.segments ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).flags = st.flags :=
  ⟨rfl,rfl,rfl,rfl⟩


-- Actual generic-boundary layer: InternScanNextCallerPrefix
theorem intern_candidate_scan_boundary_prefix {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (activeFrame : ∀ current : State, current.regs .sp=st.regs .sp → ¬halt current)
    (length : Nat)
    (bytes : NulScanBytes st length) (code : RuntimeCodeLoaded st) (entry : st.ip=214)
    (forward : st.flags.direction=false) (zero : readByteReg st .al=0)
    (active : ¬halt st)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (next : State) (remaining : Nat), count=2*(length+1)+1+remaining ∧
      BiosExecutionPrefix (halt) (2*(length+1)+1) st next world world [] ∧
      BiosExecutionUntil (halt) remaining next out world after events ∧
      InternCandidateScanPost st next length := by
  obtain ⟨scanned,scanRemaining,scanCost,scanPrefix,scanTail,scanPost⟩ :=
    intern_nul_scan_boundary_prefix activeFrame length bytes code entry forward zero active run
  have scanCode : RuntimeCodeLoaded scanned := by
    unfold RuntimeCodeLoaded
    rw [scanPost.memory,scanPost.segments]
    exact code
  have scanActive : ¬halt scanned := by
    exact activeFrame _ (scanPost.registers .sp (by decide))
  obtain ⟨remaining,jumpCost,jumpPrefix,tail,target⟩ :=
    intern_candidate_jump_boundary_head (fun current same => activeFrame current (same.trans (scanPost.registers .sp (by decide)))) scanCode scanPost.entry scanActive scanTail
  have jumpFrame := reader_strict_scan_candidate_jump_frame scanned (BitVec.ofNat 16 65514)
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


-- Actual generic-boundary layer: InternMatchCallerReturn
theorem intern_match_tail_boundary_return {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=209) (equal : st.flags.zero=true)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    count=3 ∧ InternMatchTailPost st out ∧ world=after ∧ events=[] := by
  have active := reader_caller_boundary_saved_active boundary (by omega) stack
  obtain ⟨auxiliary,remaining,equalCount,guard,tail⟩ := intern_until_cpu_head code .matchBranch entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining (internMatchTail1 st) out world after events at tail
  have branchMemory : (internMatchTail1 st).memory=st.memory := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchSegments : (internMatchTail1 st).segments=st.segments := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchRegisters : (internMatchTail1 st).regs=st.regs := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp]
  have branchEntry : (internMatchTail1 st).ip=221 := by
    simp [internMatchTail1,execute,conditionHolds,equal,setIp,entry]
  have branchCode : RuntimeCodeLoaded (internMatchTail1 st) := by
    unfold RuntimeCodeLoaded
    rw [branchMemory,branchSegments]
    exact code
  have branchStack : (internMatchTail1 st).regs .sp=original.regs .sp-2 :=
    (congrFun branchRegisters .sp).trans stack
  have branchActive := reader_caller_boundary_saved_active boundary (by omega) branchStack
  obtain ⟨popAuxiliary,retRemaining,popCount,popGuard,popTail⟩ :=
    intern_until_cpu_head branchCode .restore branchEntry (reader_boundary_until_nonempty branchActive tail) tail
  change BiosExecutionUntil (halt) retRemaining (internMatchTail2 st) out world after events at popTail
  have popCode : RuntimeCodeLoaded (internMatchTail2 st) := branchCode
  have popEntry : (internMatchTail2 st).ip=222 := by
    change (internMatchTail1 st).ip+1=222
    rw [branchEntry]
    rfl
  have popStack : (internMatchTail2 st).regs .sp=original.regs .sp := by
    change (internMatchTail1 st).regs .sp+2=original.regs .sp
    rw [branchStack]
    exact intern_saved_stack_pop _
  obtain ⟨retCount,retState,worldSame,eventSame,retIp,retSp⟩ :=
    reader_intern_boundary_return boundary popCode popEntry popStack popTail
  have countThree : count=3 := by omega
  obtain ⟨canonicalRun,canonicalPost⟩ := intern_match_tail_execution code entry equal
  have same : out=internMatchTail3 st := ArchitectureCore.full_trace_exact canonicalRun
    (by simpa only [countThree] using bios_until_steps run)
  refine ⟨countThree,?_,worldSame,eventSame⟩
  rw [same]
  exact canonicalPost

/-- Equal represented token/candidate spellings derive the real match flag.
Every arbitrary finite first-return execution then has exact comparison and
return cost, actual atom/saved pointer/caller RAM result and the full frame.
Neither a matching machine post nor a selected four-step run is assumed. -/

-- Actual generic-boundary layer: InternMatchCallerReturn
theorem intern_matching_name_boundary_return {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat} {name : List Byte}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (candidateWord : st.regs .ax=BitVec.ofNat 16 symbol)
    (savedScratch : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (es : st.segments .es=st.segments .ds)
    (counter : st.regs .cx=BitVec.ofNat 16 (name.length+1))
    (forward : st.flags.direction=false) (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    count=4 ∧ InternMatchedReturnPost st out scratch symbol (name.length+1) ∧ world=after ∧ events=[] := by
  obtain ⟨remaining,compareCount,comparePrefix,tail,compareEntry,compareStack,compareMemory,compareSegments⟩ :=
    intern_compare_boundary_head (reader_intern_saved_stack_frame boundary covered stack) code entry (reader_caller_boundary_saved_active boundary (by omega) stack) run
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ :=
    intern_token_compare_execution token candidate source destination es counter forward code entry world
  obtain ⟨prefixBios,comparePost⟩ := all (FullCore.execute .repeCmpsb 2 st) (bios_prefix_steps comparePrefix)
  have compareCode : RuntimeCodeLoaded (FullCore.execute .repeCmpsb 2 st) := by
    unfold RuntimeCodeLoaded
    rw [compareMemory,compareSegments]
    exact code
  obtain ⟨tailCount,tailPost,worldSame,eventSame⟩ := intern_match_tail_boundary_return boundary (by omega)
    compareCode compareEntry comparePost.equal (compareStack.trans stack) tail
  have countFour : count=4 := by omega
  obtain ⟨ignoredOut,existsFull,existsFullBios,existsFullPost,allFull⟩ :=
    intern_matching_name_return_execution token candidate source destination candidateWord savedScratch es counter forward code entry world
  obtain ⟨actualBios,post⟩ := allFull out (by simpa only [countFour] using bios_until_steps run)
  exact ⟨countFour,post,worldSame,eventSame⟩


-- Actual supporting frame: InternCandidateSkipCallerPrefix
private theorem reader_strict_skip_caller_cursor_decrement (offset : Nat) (bound : offset+1<65536) :
    BitVec.ofNat 16 (offset+1)-1=BitVec.ofNat 16 offset := by
  change BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1=BitVec.ofNat 16 offset
  apply BitVec.eq_of_toNat_eq
  have decrement := word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1
    (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Different represented names derive the first mismatch, its real XOR AF,
and the entire actual prefix to the next candidate197. The prefix is cut
from an arbitrary whole first-return execution; its original remaining
search/return tail, events, and caller/heap frames survive unchanged. -/

-- Actual generic-boundary layer: InternCandidateSkipCallerPrefix
theorem intern_candidate_skip_boundary_prefix {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (es : st.segments .es=st.segments .ds) (namesDifferent : tokenName≠candidateName)
    (lengthBound : tokenName.length+1<65536)
    (counter : st.regs .cx=BitVec.ofNat 16 (tokenName.length+1))
    (forward : st.flags.direction=false) (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (matchedBytes : Nat) (next : State) (remaining : Nat),
      matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=5+2*(candidateName.length-matchedBytes+1)+remaining ∧
      BiosExecutionPrefix (halt) (5+2*(candidateName.length-matchedBytes+1)) st next world world [] ∧
      BiosExecutionUntil (halt) remaining next out world after events ∧
      InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
  let compared := FullCore.execute .repeCmpsb 2 st
  obtain ⟨compareRemaining,compareCost,comparePrefix,compareTail,compareEntry,compareStack,compareMemory,compareSegments⟩ :=
    intern_compare_boundary_head (reader_intern_saved_stack_frame boundary covered stack) code entry (reader_caller_boundary_saved_active boundary (by omega) stack) run
  obtain ⟨matchedBytes,ignored,prefixBound,cursorBound,existsRun,existsBios,existsPost,all⟩ :=
    intern_token_mismatch_execution token candidate source destination es namesDifferent lengthBound counter forward code entry world
  obtain ⟨prefixBios,comparePost⟩ := all compared (bios_prefix_steps comparePrefix)
  have compareCode : RuntimeCodeLoaded compared := by
    unfold RuntimeCodeLoaded
    rw [compareMemory,compareSegments]
    exact code
  obtain ⟨auxiliary,prepRemaining,prepCost,prepPrefix,prepTail,prepPost⟩ :=
    intern_mismatch_boundary_prefix (reader_intern_saved_stack_frame boundary covered (compareStack.trans stack)) compareCode compareEntry comparePost.different
      (reader_caller_boundary_saved_active boundary (by omega) (compareStack.trans stack)) compareTail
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
    simpa only [Nat.add_assoc] using reader_strict_skip_caller_cursor_decrement (symbol+matchedBytes) bound
  have preparedForward : prepared.flags.direction=false := prepPost.direction.trans (comparePost.direction.trans forward)
  have preparedStack : prepared.regs .sp=original.regs .sp-2 :=
    (prepPost.registers .sp (by decide) (by decide)).trans (compareStack.trans stack)
  have bytes := symbol_name_nul_scan_suffix represented cursorBound preparedDestination preparedEs
  obtain ⟨next,remaining,scanCost,scanPrefix,tail,scanPost⟩ :=
    intern_candidate_scan_boundary_prefix (reader_intern_saved_stack_frame boundary covered preparedStack) (candidateName.length-matchedBytes) bytes preparedCode prepPost.entry
      preparedForward prepPost.accumulator (reader_caller_boundary_saved_active boundary (by omega) preparedStack) prepTail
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
  have firstPrefix : BiosExecutionPrefix (halt) 4 st prepared world world [] := by
    simpa only [List.nil_append] using bios_prefix_append comparePrefix prepPrefix
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,tail,post⟩
  have cost : 5+2*(candidateName.length-matchedBytes+1)=4+(2*(candidateName.length-matchedBytes+1)+1) := by omega
  rw [cost]
  simpa only [List.nil_append] using bios_prefix_append firstPrefix scanPrefix


-- Actual generic-boundary layer: InternCandidateCallerCases
theorem intern_candidate_matched_boundary_return {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat} {name : List Byte}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name) (nonempty : name≠[])
    (saved : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (counter : st.regs .bp=BitVec.ofNat 16 (name.length+1))
    (es : st.segments .es=st.segments .ds) (forward : st.flags.direction=false)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    count=10 ∧ InternCandidateMatchedPost st out scratch symbol ∧ world=after ∧ events=[] := by
  obtain ⟨remaining,setupCost,setupPrefix,tail,setup⟩ :=
    intern_candidate_prelude_boundary_prefix boundary (by omega) code entry zero stack run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  obtain ⟨tailCount,tailPost,worldSame,eventSame⟩ := intern_matching_name_boundary_return boundary (by omega)
    ready.token ready.name ready.source ready.destination ready.candidateWord ready.saved ready.segments ready.counter
      ready.direction ready.code ready.entry (setup.stack.trans stack) tail
  have countTen : count=10 := by omega
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ :=
    intern_candidate_matched_execution token candidate nonempty saved destination counter es forward code entry zero world
  obtain ⟨actualBios,post⟩ := all out (by simpa only [countTen] using bios_until_steps run)
  exact ⟨countTen,post,worldSame,eventSame⟩

/-- A different represented candidate197 yields its real first mismatch
and complete guarded setup/rejection prefix to the next record. The same
arbitrary caller-return tail survives, including the original BIOS events. -/

-- Actual generic-boundary layer: InternCandidateCallerCases
theorem intern_candidate_rejected_boundary_prefix {halt : State → Prop} {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (nonempty : candidateName≠[]) (namesDifferent : tokenName≠candidateName)
    (saved : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (counter : st.regs .bp=BitVec.ofNat 16 (tokenName.length+1))
    (es : st.segments .es=st.segments .ds) (forward : st.flags.direction=false)
    (lengthBound : tokenName.length+1<65536)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (matchedBytes : Nat) (next : State) (remaining : Nat),
      matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=11+2*(candidateName.length-matchedBytes+1)+remaining ∧
      BiosExecutionPrefix (halt) (11+2*(candidateName.length-matchedBytes+1)) st next world world [] ∧
      BiosExecutionUntil (halt) remaining next out world after events ∧
      InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
  obtain ⟨setupRemaining,setupCost,setupPrefix,tail,setup⟩ :=
    intern_candidate_prelude_boundary_prefix boundary (by omega) code entry zero stack run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,skipCost,skipPrefix,remainingRun,skipPost⟩ :=
    intern_candidate_skip_boundary_prefix boundary (by omega) ready.token ready.name ready.source ready.destination ready.segments namesDifferent
      lengthBound ready.counter ready.direction ready.code ready.entry (setup.stack.trans stack) tail
  have post : InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
    refine ⟨skipPost.entry,skipPost.destination,skipPost.ax,?_,skipPost.memory.trans setup.memory,
      skipPost.segments.trans setup.segments,skipPost.direction.trans setup.direction,
      skipPost.interrupt.trans setup.interrupt,skipPost.trap.trans setup.trap⟩
    intro reg notDi notAx notSi notCx
    exact (skipPost.registers reg notDi notAx notSi notCx).trans (setup.registers reg notSi notCx notAx)
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,remainingRun,post⟩
  have cost : 11+2*(candidateName.length-matchedBytes+1)=6+(5+2*(candidateName.length-matchedBytes+1)) := by omega
  rw [cost]
  simpa only [List.nil_append] using bios_prefix_append setupPrefix skipPrefix


-- Actual generic-boundary layer: InternOrderedSearchCallerReturn
theorem intern_ordered_search_boundary_return {halt : State → Prop} {base original : State} {scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (found : firstInitialName token records=some result)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      BiosExecutionUntil (halt) count current out world after events →
      InternCandidateMatchedPost base out scratch result ∧ world=after ∧ events=[] := by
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
    intro current out count world after events frame entry destination run
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      subst name
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨actualCost,post,worldSame,eventSame⟩ := intern_candidate_matched_boundary_return boundary (by omega)
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2
        input.saved (by rw [parsed.1]; exact destination) input.counter input.segments input.direction
        (intern_search_code code frame) entry input.zero input.stack run
      exact ⟨by simpa only [chosen] using intern_search_matched_post frame post,worldSame,eventSame⟩
    · have later : firstInitialName token rest=some result := by
        simpa only [firstInitialName,if_neg equal] using found
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,actualCost,actualPrefix,tail,rejectPost⟩ :=
        intern_candidate_rejected_boundary_prefix boundary (by omega) (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      exact ih tailScan later nextFrame rejectPost.entry nextDestination tail


-- Actual generic-boundary layer: InternMissingCopyCallerPrefix
theorem intern_missing_copy_boundary_prefix {halt : State → Prop} {base original : State} {scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary original halt)
    (covered : 2≤(original.regs .sp).toNat)
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (missing : firstInitialName token records=none)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      BiosExecutionUntil (halt) count current out world after events →
      ∃ (prefixCount : Nat) (copyState : State) (remaining : Nat), count=prefixCount+remaining ∧
        BiosExecutionPrefix (halt) prefixCount current copyState world world [] ∧
        BiosExecutionUntil (halt) remaining copyState out world after events ∧
        InternMissingCopyEntryPost base copyState scratch finish token := by
  revert scan missing
  induction records generalizing start with
  | nil =>
    intro scan missing
    have atFinish : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
    intro current out count world after events frame entry destination run
    have input := intern_search_caller_input frame saved counter es forward zero stack
    obtain ⟨remaining,setupCost,setupPrefix,tail,setup⟩ := intern_candidate_prelude_boundary_prefix boundary (by omega)
      (intern_search_code code frame) entry input.zero input.stack run
    let prepared := internCandidateTail4 (internCandidateReload2 current)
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
    exact ⟨6,prepared,remaining,by omega,setupPrefix,tail,copyPost⟩
  | cons head rest ih =>
    intro scan missing
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    intro current out count world after events frame entry destination run
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest=none := by
        simpa only [firstInitialName,if_neg equal] using missing
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,rejectCost,rejectPrefix,tail,rejectPost⟩ :=
        intern_candidate_rejected_boundary_prefix boundary (by omega) (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨tailCount,copyState,rest,tailCost,tailPrefix,copyTail,copyPost⟩ :=
        ih tailScan later nextFrame rejectPost.entry nextDestination tail
      refine ⟨11+2*(name.length-matchedBytes+1)+tailCount,copyState,rest,by omega,?_,copyTail,copyPost⟩
      simpa only [List.nil_append] using bios_prefix_append rejectPrefix tailPrefix


-- Actual generic-boundary layer: InternEntryCallerPrefix
theorem intern_save_boundary_prefix {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (halt) 1 st (internSave st) world world [] ∧
      BiosExecutionUntil (halt) remaining (internSave st) out world after events ∧
      InternSavePost semantic st (internSave st) scratch token records finish := by
  have active : ¬halt st := reader_caller_boundary_same_active boundary rfl
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .save entry
    (reader_boundary_until_nonempty active run) run
  change BiosExecutionUntil (halt) remaining (internSave st) out world after events at tail
  have actual : RuntimeCore.Step st (internSave st) := ⟨auxiliary,intern_site_step code .save entry auxiliary⟩
  have saved := intern_save_represented_execution rep tokenRep scanRep scratchStart scratchFinish code entry cs ss lower upper
    atomicBelow tokenSeparate tableSeparate world
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,saved.2.2.1⟩


-- Actual generic-boundary layer: InternEntryCallerPrefix
theorem intern_entry_boundary_prefix {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat=scratch) (scratchFinish : (st.regs .di).toNat=scratch+token.length)
    (countBound : token.length+1<65536)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2)
    (tokenSeparate : scratch+token.length<(st.regs .sp).toNat-2 ∨ (st.regs .sp).toNat≤scratch)
    (tableSeparate : finish<(st.regs .sp).toNat-2)
    (run : BiosExecutionUntil (halt) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+5 ∧
      BiosExecutionPrefix (halt) 5 st (internPreparation4 auxiliary (internSave st)) world world [] ∧
      BiosExecutionUntil (halt) remaining (internPreparation4 auxiliary (internSave st)) out world after events ∧
      InternEntryCallerPost semantic st (internPreparation4 auxiliary (internSave st)) scratch finish token records := by
  obtain ⟨saveRemaining,saveCost,savePrefix,saveTail,savePost⟩ := intern_save_boundary_prefix boundary rep tokenRep scanRep
    scratchStart scratchFinish code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
  obtain ⟨auxiliary,remaining,prepCost,prepPrefix,tail,prepPost⟩ := intern_preparation_boundary_prefix (reader_intern_saved_stack_frame boundary (by omega) savePost.stack) savePost.code savePost.entry
    (reader_caller_boundary_saved_active (offset := 2) boundary (by omega) savePost.stack) saveTail
  let prepared := internPreparation4 auxiliary (internSave st)
  have typed := intern_preparation_eval_memory savePost.representation prepPost
  change EvalMemoryRep (internPreparedState semantic st) prepared at typed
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
  have savedSp : prepared.regs .sp=(internSave st).regs .sp := prepPost.registers .sp (by decide) (by decide)
  have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
    simp only [loadWord,prepPost.memory,prepPost.segments,savedSp]
    exact savePost.savedPointer
  have post : InternEntryCallerPost semantic st prepared scratch finish token records := by
    refine ⟨typed,intern_preparation_token savePost.tokenRep prepPost,
      intern_preparation_symbol_scan savePost.scanRep prepPost,preparedCode,prepPost.entry,savedSp.trans savePost.stack,
      preparedSaved,counter,prepPost.candidateWord,?_,prepPost.segments.trans savePost.segments,
      prepPost.direction.trans (congrArg (fun flags => flags.direction) savePost.flags),
      prepPost.interrupt.trans (congrArg (fun flags => flags.interrupt) savePost.flags),
      prepPost.trap.trans (congrArg (fun flags => flags.trap) savePost.flags),?_⟩
    · intro reg notSp notBp notDi
      exact (prepPost.registers reg notBp notDi).trans (savePost.registers reg notSp)
    · intro offset above bounded
      have word : loadWord prepared .ss offset=loadWord (internSave st) .ss offset := by
        unfold loadWord
        rw [prepPost.memory,prepPost.segments]
      exact word.trans (savePost.callerWords offset above bounded)
  refine ⟨auxiliary,remaining,by omega,?_,tail,post⟩
  simpa only [List.nil_append] using bios_prefix_append savePrefix prepPrefix


-- Actual generic-boundary layer: InternFoundCallerReturn
theorem intern_found_boundary_return {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish symbol : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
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
    (run : BiosExecutionUntil (halt) count st out world after events) :
    InternFoundProcedurePost semantic st out scratch symbol token records finish ∧ world=after ∧ events=[] := by
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost⟩ := intern_entry_boundary_prefix boundary rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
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
  obtain ⟨matched,worldSame,eventSame⟩ := intern_ordered_search_boundary_return boundary (by omega) preparedPost.tokenRep preparedPost.scanRep
    found preparedPost.saved preparedPost.counter countBound preparedEs (preparedPost.direction.trans forward)
      preparedPost.code preparedZero preparedPost.stack (intern_search_frame_refl prepared)
      preparedPost.entry preparedPost.destination tail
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
    change st.regs .sp-2+4=st.regs .sp+2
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
  exact ⟨post,worldSame,eventSame⟩


-- Actual generic-boundary layer: InternNewNameCallerReturn
theorem intern_new_name_boundary_return {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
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
    (run : BiosExecutionUntil (halt) count st out world after events) :
    InternNewNameProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] := by
  obtain ⟨auxiliary,entryRemaining,entryCost,entryPrefix,entryTail,preparedPost⟩ := intern_entry_boundary_prefix boundary rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper
    (by intro offset car cdr defined; have extent := fields offset car cdr defined; omega)
    tokenSeparate (by omega) run
  let prepared := internPreparation4 auxiliary (internSave st)
  have preparedEs : prepared.segments .es=prepared.segments .ds := by
    rw [preparedPost.segments]
    exact es.trans rep.heap.ds.symm
  have preparedZero : readByteReg prepared .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [preparedPost.registers .bx (by decide) (by decide) (by decide)]
    exact zero
  have preparedForward : prepared.flags.direction=false := preparedPost.direction.trans forward
  obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry⟩ :=
    intern_missing_copy_boundary_prefix boundary (by omega) preparedPost.tokenRep preparedPost.scanRep missing preparedPost.saved
      preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack
      (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination entryTail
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
  obtain ⟨copyCount,outCode,copyPost,worldSame,eventSame⟩ := reader_intern_copy_boundary_return boundary (by omega) copyEntry.source copyEntry.destination
    copyEntry.counter copyForward copyDs copyEs copySs copyCs sourceEnd destinationEnd codeSeparate
    (by rw [copySpNat]; omega) (by rw [copySpNat]; omega)
    (intern_search_code preparedPost.code copyEntry.frame) copyEntry.entry copyStack copyTail
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_missing_copy_return_execution
    preparedPost.representation preparedPost.tokenRep preparedPost.scanRep missing nonempty preparedScratch copyEntry
    preparedPost.code preparedCs preparedSs preparedEsBoot preparedForward sourceEnd destinationEnd codeSeparate
    copyTokenSeparate (by rw [preparedStackNat]; omega) (by rw [preparedStackNat]; omega) fields preparedEmpty world
  obtain ⟨actualBios,result⟩ := all out (by simpa only [copyCount] using bios_until_steps copyTail)
  have caller : loadWord prepared .ss (st.regs .sp)=loadWord st .ss (st.regs .sp) :=
    preparedPost.callerWords (st.regs .sp) (Nat.le_refl _) upper
  have returned : out.ip=loadWord st .ss (st.regs .sp) := by
    rw [result.returned,preparedPost.stack,intern_saved_stack_pop]
    exact caller
  have outStack : out.regs .sp=st.regs .sp+2 := by
    rw [result.stack,preparedPost.stack]
    change st.regs .sp-2+4=st.regs .sp+2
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
  exact ⟨post,worldSame,eventSame⟩


-- Actual generic-boundary layer: InternProcedureCallerReturn
theorem intern_procedure_boundary_return {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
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
    (run : BiosExecutionUntil (halt) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] := by
  cases lookup : firstInitialName token records with
  | none =>
    have resources := appendResources lookup
    obtain ⟨result,worldSame,eventSame⟩ := intern_new_name_boundary_return boundary rep tokenRep scanRep lookup
      nonempty scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper tokenSeparate
      resources.sourceEnd resources.destinationEnd resources.codeSeparate resources.tokenSeparate resources.stackSeparate
      resources.fields resources.empty run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_new lookup] using result.resultWord
      · simpa only [intern_name_new lookup] using result.resultBound
      · simpa only [intern_name_new lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame⟩
  | some symbol =>
    obtain ⟨result,worldSame,eventSame⟩ := intern_found_boundary_return boundary rep tokenRep scanRep lookup
      scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow tokenSeparate tableSeparate run
    have post : InternProcedurePost semantic st out scratch finish token records := by
      refine ⟨result.representation,result.code,?_,?_,result.restoredFrontier,result.returned,result.stack,
        result.tokenRep,?_,intern_name_first_match token records finish,result.registers,result.segments,
        result.direction,result.interrupt,result.trap,result.callerWords⟩
      · simpa only [intern_name_existing lookup] using result.resultWord
      · simpa only [intern_name_existing lookup] using result.resultBound
      · simpa only [intern_name_existing lookup] using result.scanRep
    exact ⟨post,worldSame,eventSame⟩


-- Actual generic-boundary layer: InternReaderSpareBytes
theorem intern_reader_spare_boundary_return {halt : State → Prop} {count : Nat} {semantic : AssemblyLisp.EvalState}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish limit : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    
    (boundary : ReaderCallerBoundary st halt)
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
    (run : BiosExecutionUntil (halt) count st out world after events) :
    InternProcedurePost semantic st out scratch finish token records ∧ world=after ∧ events=[] ∧
      ReaderSpareBytes out (internName token records finish).finish limit := by
  obtain ⟨post,worldSame,eventSame⟩ := intern_procedure_boundary_return boundary rep tokenRep scanRep nonempty
    scratchStart scratchFinish countBound code entry es forward zero cs ss lower upper atomicBelow
    tokenSeparate tableSeparate appendResources run
  obtain ⟨auxiliary,remaining,entryCost,entryPrefix,tail,preparedPost⟩ := intern_entry_boundary_prefix boundary rep tokenRep scanRep
    scratchStart scratchFinish countBound code entry cs ss lower upper atomicBelow tokenSeparate tableSeparate run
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
  have preserved : ReaderSpareBytes out (internName token records finish).finish limit := by
    cases lookup : firstInitialName token records with
    | some symbol =>
      obtain ⟨matched,ignoredWorld,ignoredEvents⟩ := intern_ordered_search_boundary_return boundary (by omega) preparedPost.tokenRep
        preparedPost.scanRep lookup preparedPost.saved preparedPost.counter countBound preparedEs preparedForward
        preparedPost.code preparedZero preparedPost.stack (intern_search_frame_refl prepared)
        preparedPost.entry preparedPost.destination tail
      rw [intern_name_existing lookup]
      refine ⟨preparedSpare.ordered,preparedSpare.bounded,?_⟩
      intro offset above below
      rw [matched.memory,matched.segments]
      exact preparedSpare.bytes offset above below
    | none =>
      have resources := appendResources lookup
      have appendedWithin : finish+token.length+1≤limit := by simpa only [intern_name_new lookup] using within
      obtain ⟨searchCount,copyState,copyRemaining,searchCost,searchPrefix,copyTail,copyEntry⟩ :=
        intern_missing_copy_boundary_prefix boundary (by omega) preparedPost.tokenRep preparedPost.scanRep lookup preparedPost.saved
          preparedPost.counter countBound preparedEs preparedForward preparedPost.code preparedZero preparedPost.stack
          (intern_search_frame_refl prepared) preparedPost.entry preparedPost.destination tail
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
      obtain ⟨copyCount,outCode,copyPost,ignoredWorld,ignoredEvents⟩ := reader_intern_copy_boundary_return boundary (by omega)
        copyEntry.source copyEntry.destination copyEntry.counter copyForward copyDs copyEs copySs copyCs
        resources.sourceEnd resources.destinationEnd resources.codeSeparate
        (by rw [copySpNat]; have bound := resources.stackSeparate; omega)
        (by rw [copySpNat]; omega) (intern_search_code preparedPost.code copyEntry.frame)
        copyEntry.entry copyStack copyTail
      rw [intern_name_new lookup]
      refine ⟨copiedSpare.ordered,copiedSpare.bounded,?_⟩
      intro offset above below
      rw [copyPost.memory,copyPost.segments]
      have copiedSegments : (internCopy copyState).segments=copyState.segments := (intern_copy_data_frame copyState).2.1
      simpa only [copiedSegments] using copiedSpare.bytes offset above below
  exact ⟨post,worldSame,eventSame,preserved⟩


-- Actual generic-boundary layer: GetObjectTokenAtomCallerReturn
theorem get_object_token_atom_boundary_return {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {returned middle out : State} {world after : BiosWorld} {events : List BiosEvent} {count : Nat} {pending : Byte} {keys : List BiosKey}
    {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    
    (boundary : ReaderCallerBoundary returned halt)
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
    (run : BiosExecutionUntil (halt) count middle out world after events) :
    InternProcedurePost (keyboardEchoState semantic result.cache) returned out
      (32768+4*semantic.data.next) finish result.token records ∧ world=after ∧ events=[] := by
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
  have middleBoundary := reader_intern_boundary_reanchor boundary (congrFun branch.frame.registers .sp)
  have actualRun := run
  obtain ⟨post,worldSame,eventSame⟩ := intern_procedure_boundary_return middleBoundary branch.representation branch.token branch.symbols
    nonempty indices.1 indices.2.1 indices.2.2.1 branch.code entry
    (by simpa only [branch.frame.segments] using es) (branch.frame.direction.trans forward) actualZero
    (by simpa only [branch.frame.segments] using cs) (by simpa only [branch.frame.segments] using ss)
    (by simpa only [branch.frame.registers] using lower) (by simpa only [branch.frame.registers] using upper)
    (by simpa only [keyboardEchoState,branch.frame.registers] using fields)
    (Or.inr indices.2.2.2) (by simpa only [branch.frame.registers] using tableSeparate)
    (fun missing => get_object_append_resources (appendResources missing) branch.frame) actualRun
  exact ⟨get_object_intern_post branch.frame post,worldSame,eventSame⟩


-- Actual generic-boundary layer: GetObjectAtomSegmentedBackward
theorem get_object_atom_boundary_segmented_backward {halt : State → Prop} {semantic : AssemblyLisp.EvalState}
    {before stopped returned middle out : State} {world after final : BiosWorld}
    {finish count internCount : Nat} {records : List (Nat × List Byte)}
    {events internEvents : List BiosEvent}
    
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped returned)
    (branchRun : ArchitectureCore.Steps 2 returned middle) (internEntry : middle.ip=189)
    (internRun : BiosExecutionUntil (halt) internCount middle out after final internEvents) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧ result.token≠[40] ∧
      ArchitectureCore.Steps ((count+5)+internCount) before out ∧
      BiosExecution ((count+5)+internCount) before out world final events ∧
      GetObjectAtomPost semantic before out final records finish result ∧ internEvents=[] := by
  obtain ⟨result,branchSteps,branchBios,observed,notOpening,branch,tokenPost,returnedStack⟩ :=
    get_object_token_branch_backward assumptions rep scan code entry room forward cs es ss lower upper fields
      tableSeparate zero run suffixRun branchRun internEntry
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper
    fields tableSeparate zero world
  obtain ⟨scanRemaining,scanCount,scanTail⟩ := get_object_token_until_call code entry (bios_until_stopped run) run
  have callRegs := get_object_token_call_registers before
  have returnedSegments : returned.segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have returnedForward : returned.flags.direction=false := tokenPost.direction.trans prepared.forward
  have returnedZero : readByteReg returned .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prepared.zero
  have returnedUpper : (returned.regs .sp).toNat+1<32768 := by rw [returnedStack]; exact upper
  have actualAppend : firstInitialName result.token records=none →
      InternAppendResources (keyboardEchoState semantic result.cache) returned
        (32768+4*semantic.data.next) finish result.token := by
    intro missing
    have calledResources := get_object_token_call_append_resources (appendResources result observed missing)
      entry rep.heap.ds ss lower upper
    exact get_token_procedure_append_resources assumptions prepared.representation prepared.symbols prepared.code
      prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixRun tokenPost calledResources
  have returnedBoundary := reader_intern_boundary_reanchor boundary returnedStack
  have callerRun := internRun
  obtain ⟨internPost,worldSame,eventSame⟩ := get_object_token_atom_boundary_return returnedBoundary branch observed notOpening
    ((congrFun returnedSegments .es).trans es) returnedForward returnedZero
    ((congrFun returnedSegments .cs).trans cs) ((congrFun returnedSegments .ss).trans ss)
    (by rw [returnedStack]; omega) returnedUpper
    (by intro symbol car cdr defined; rw [returnedStack]; have below := fields symbol car cdr defined; omega)
    (by rw [returnedStack]; omega) actualAppend callerRun
  subst final
  subst internEvents
  have semanticResult := get_object_token_atom_semantic_result branch returnedUpper internPost
  have fullRun : BiosExecution ((count+5)+internCount) before out world after events := by
    simpa only [List.append_nil] using bios_execution_append branchBios (bios_until_raw internRun)
  have originalCaller : loadWord returned .ss (before.regs .sp)=
      loadWord before .ss (before.regs .sp) :=
    get_object_token_return_caller_word tokenPost entry ss lower upper (Nat.le_refl _) upper
  have returnedIp : out.ip=loadWord before .ss (before.regs .sp) := by
    rw [internPost.returned,returnedStack]
    exact originalCaller
  have stack : out.regs .sp=before.regs .sp+2 := by
    rw [internPost.stack,returnedStack]
  have pending : readByteReg out .dl=result.pending := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [internPost.registers .dx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact tokenPost.pending
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have aboveReturned : (returned.regs .sp).toNat≤offset.toNat := by rw [returnedStack]; exact above
    exact (internPost.callerWords offset aboveReturned bound).trans
      (get_object_token_return_caller_word tokenPost entry ss lower upper above bound)
  have registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg := by
    intro reg notAx notDx notSp notBp notSi notDi
    have tokenFrame := (tokenPost.registers reg notAx notDx notSp notBp notSi notDi).trans (callRegs.2.1 reg notSp)
    by_cases cx : reg=.cx
    · subst reg
      exact internPost.restored.trans tokenFrame
    · exact (internPost.registers reg notAx cx notSp notSi notDi notBp).trans tokenFrame
  have post : GetObjectAtomPost semantic before out after records finish result :=
    ⟨semanticResult.1,internPost.code,semanticResult.2.1,internPost.resultBound,internPost.tokenRep,
      semanticResult.2.2,internPost.firstMatch,returnedIp,stack,pending,tokenPost.remaining,
      internPost.segments.trans returnedSegments,
      internPost.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      internPost.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      internPost.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),caller,registers⟩
  exact ⟨result,observed,notOpening,bios_execution_steps fullRun,fullRun,post,rfl⟩


-- Actual generic-boundary layer: GetObjectAtomReaderBackward
theorem get_object_atom_boundary_reader_backward {halt : State → Prop} {reader : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token)
    (run : BiosExecutionUntil (halt) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      (result.token≠[40] →
        AssemblyReader.Read (tokenReaderContext before) reader
          (readerAtomState (tokenReaderContext before) reader result) (readerAtomValue reader result) events ∧
        AssemblyReaderRep (readerAtomState (tokenReaderContext before) reader result) out after ∧
        out.regs .ax=encodePtr (readerAtomValue reader result) ∧
        GetObjectAtomPost reader.eval before out after reader.records reader.finish result ∧
        events=AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_object_boundary_token_branch boundary assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [← rep.pending,rep.environment]
    exact observed
  refine ⟨result,semanticObserved,?_⟩
  intro notOpening
  have internEntry : middle.ip=189 := by simpa only [if_neg notOpening] using branch.entry
  have actualAppend : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token := by
    intro candidate candidateObserved missing
    have same : candidate=result := Option.some.inj (candidateObserved.symm.trans observed)
    subst candidate
    exact appendResources result semanticObserved notOpening missing
  obtain ⟨atomicResult,atomicObserved,atomicNotOpening,steps,bios,post,tailEmpty⟩ :=
    get_object_atom_boundary_segmented_backward boundary assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero actualAppend scanRun suffixSteps dispatchSteps internEntry callerTail
  have same : atomicResult=result := Option.some.inj (atomicObserved.symm.trans observed)
  subst atomicResult
  have eventSame : events=scanEvents := by rw [eventOrder,tailEmpty,List.append_nil]
  rw [← cost] at steps bios
  rw [← eventSame] at bios
  obtain ⟨computed,computedScan,trace⟩ := get_object_scan_events assumptions rep.evaluation rep.symbols
    code entry room forward cs es ss lower upper fields tableSeparate zero scanRun
  have computedSame : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have semanticTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    rw [eventSame]
    simpa only [AssemblyReader.scanEvents,rep.environment] using trace
  have semanticRun : AssemblyReader.Read (tokenReaderContext before) reader
      (readerAtomState (tokenReaderContext before) reader result) (readerAtomValue reader result) events := by
    rw [semanticTrace]
    exact reader_atom_derivation semanticObserved notOpening
  have represented := assembly_reader_atom_return_rep rep semanticRun bios post
  exact ⟨semanticRun,represented,post.result,post,semanticTrace⟩


theorem get_object_atom_reader_spare_boundary_backward {halt : State → Prop} {reader : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {count limit : Nat}
    {events : List BiosEvent} {expected : TokenScanResult}
    (boundary : ReaderCallerBoundary before halt)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (spare : ReaderSpareBytes before reader.finish limit) (separate : limit<(before.regs .sp).toNat-10)
    (within : (internName expected.token reader.records reader.finish).finish≤limit)
    (expectedScan : scanToken reader.pending [] reader.eval.world.keys=some expected) (notOpening : expected.token≠[40])
    (appendResources : firstInitialName expected.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish expected.token)
    (run : BiosExecutionUntil halt count before out world after events) :
    ReaderSpareBytes out (internName expected.token reader.records reader.finish).finish limit := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_object_boundary_token_branch boundary assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [←rep.pending,rep.environment]
    exact observed
  have same : result=expected := Option.some.inj (semanticObserved.symm.trans expectedScan)
  subst result
  have prepared := get_object_token_entry_resources rep.evaluation rep.symbols code entry forward cs es ss
    lower upper fields tableSeparate zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_object_token_until_call code entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getObjectTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans rep.pending,rep.environment⟩
  have calledSpare : ReaderSpareBytes (getObjectTokenCall before) reader.finish limit :=
    get_object_token_call_spare_bytes spare rep.evaluation.heap.ds cs ss (by omega) upper (by omega)
  obtain ⟨computed,computedScan,scanCpu,scanBios,scanPost,scanRep,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) assumptions calledRep
      prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have computedSame : computed=expected := Option.some.inj (computedScan.symm.trans expectedScan)
  subst computed
  have callRegs := get_object_token_call_registers before
  have returnedSegments : returned.segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have returnedAppend : firstInitialName expected.token reader.records=none →
      InternAppendResources (keyboardEchoState reader.eval expected.cache) returned
        (32768+4*reader.eval.data.next) reader.finish expected.token := by
    intro missing
    have calledResources := get_object_token_call_append_resources (appendResources missing) entry rep.evaluation.heap.ds ss lower upper
    exact get_token_procedure_append_resources assumptions prepared.representation prepared.symbols prepared.code prepared.entry
      room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields
      prepared.tableSeparate prepared.zero scanTail suffixSteps tokenPost calledResources
  have middleSpare : ReaderSpareBytes middle reader.finish limit := by
    refine ⟨returnedSpare.ordered,returnedSpare.bounded,?_⟩
    intro offset above below
    rw [branch.frame.memory,branch.frame.segments]
    exact returnedSpare.bytes offset above below
  have middleSegments : middle.segments=before.segments := branch.frame.segments.trans returnedSegments
  have middleForward : middle.flags.direction=false := branch.frame.direction.trans (tokenPost.direction.trans prepared.forward)
  have returnedZero : readByteReg returned .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prepared.zero
  have middleZero : readByteReg middle .bh=0 := by
    simpa only [readByteReg,branch.frame.registers] using returnedZero
  have start : (middle.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [branch.representation.heap.frontier,encodeCell_toNat branch.representation.heap.capacity]
    rfl
  have destination : (middle.regs .di).toNat=32768+4*reader.eval.data.next+expected.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have countBound : expected.token.length+1<65536 := by have bound := branch.token.bound; omega
  have middleBoundary := reader_intern_boundary_reanchor boundary middleStack
  have actualTail := callerTail
  have internEntry : middle.ip=189 := by simpa only [if_neg notOpening] using branch.entry
  obtain ⟨internPost,worldSame,eventSame,preserved⟩ := intern_reader_spare_boundary_return middleBoundary middleSpare
    (by rw [middleStack]; omega) within branch.representation branch.token branch.symbols
    (by intro empty; simp only [empty,List.length_nil] at nonempty; omega)
    start destination countBound branch.code internEntry
    ((congrFun middleSegments .es).trans es) middleForward middleZero
    ((congrFun middleSegments .cs).trans cs) ((congrFun middleSegments .ss).trans ss)
    (by rw [middleStack]; omega) (by rw [middleStack]; exact upper)
    (by intro symbol car cdr defined; rw [middleStack]; have bound := fields symbol car cdr defined; omega)
    (Or.inr (by rw [middleStack]; omega)) (by rw [middleStack]; omega)
    (fun missing => get_object_append_resources (returnedAppend missing) branch.frame) actualTail
  exact preserved


theorem reader_strict_atom_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult} {limit budget : Nat}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (notOpening : result.token≠[40]) (allowance : AssemblyReader.localStackAllowance≤budget) :
    ReaderReadObservedGoal reader (readerAtomState readerMachineContext reader result) limit budget
      (readerAtomValue reader result) (AssemblyReader.scanEvents readerMachineContext reader result) := by
  intro before world whole spare pre count actual next actualEvents original
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have semantic := reader_atom_derivation (context := readerMachineContext) observedScan notOpening
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have resources := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources
    (by change 16≤budget at allowance; omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  have separate : limit<(before.regs .sp).toNat-10 := by
    have floor := whole.names.limitFloor
    change 16≤budget at allowance
    omega
  have appendResources : ∀ candidate : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token := by
    intro candidate scanned different missing
    have same : candidate=result := Option.some.inj (scanned.symm.trans observedScan)
    subst candidate
    exact reader_atom_append_resources_of_whole observedScan whole allowance spare missing
  obtain ⟨computed,computedScan,atomic⟩ := get_object_atom_boundary_reader_backward (reader_caller_boundary_strict resources.upper) (firmware.assumptions reader)
    pre.representation pre.code pre.entry room pre.forward pre.cs pre.es pre.ss resources.lower resources.upper
    resources.fields resources.table zero appendResources original
  have same : computed=result := Option.some.inj (computedScan.symm.trans observedScan)
  subst computed
  obtain ⟨actualSemantic,represented,resultWord,post,eventSound⟩ := atomic notOpening
  have representedExact : AssemblyReaderRep (readerAtomState readerMachineContext reader result) actual next := by
    simpa only [context] using represented
  have readerPost := reader_procedure_post_of_strong (reader_atom_return_post representedExact post)
  have finalSpare := get_object_atom_reader_spare_boundary_backward (reader_caller_boundary_strict resources.upper) (firmware.assumptions reader) pre.representation pre.code
    pre.entry room pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero
    spare separate whole.names.within observedScan notOpening
    (fun missing => reader_atom_append_resources_of_whole observedScan whole allowance spare missing) original
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result := by
    simpa only [context] using eventSound
  exact ⟨readerPost,finalSpare,eventsExact,representedExact.environment.symm,
    bios_until_steps original,bios_until_raw original⟩


end SectorLisp.X86
#print axioms SectorLisp.X86.reader_intern_saved_stack_frame
#print axioms SectorLisp.X86.reader_intern_boundary_reanchor
#print axioms SectorLisp.X86.intern_preparation_boundary_prefix
#print axioms SectorLisp.X86.intern_candidate_reload_boundary_prefix
#print axioms SectorLisp.X86.intern_candidate_tail_boundary_prefix
#print axioms SectorLisp.X86.intern_candidate_prelude_boundary_prefix
#print axioms SectorLisp.X86.intern_compare_boundary_head
#print axioms SectorLisp.X86.intern_mismatch_boundary_prefix
#print axioms SectorLisp.X86.intern_scan_boundary_step
#print axioms SectorLisp.X86.intern_nul_scan_boundary_prefix
#print axioms SectorLisp.X86.intern_candidate_jump_boundary_head
#print axioms SectorLisp.X86.intern_candidate_scan_boundary_prefix
#print axioms SectorLisp.X86.intern_match_tail_boundary_return
#print axioms SectorLisp.X86.intern_matching_name_boundary_return
#print axioms SectorLisp.X86.intern_candidate_skip_boundary_prefix
#print axioms SectorLisp.X86.intern_candidate_matched_boundary_return
#print axioms SectorLisp.X86.intern_candidate_rejected_boundary_prefix
#print axioms SectorLisp.X86.intern_ordered_search_boundary_return
#print axioms SectorLisp.X86.intern_missing_copy_boundary_prefix
#print axioms SectorLisp.X86.intern_save_boundary_prefix
#print axioms SectorLisp.X86.intern_entry_boundary_prefix
#print axioms SectorLisp.X86.intern_found_boundary_return
#print axioms SectorLisp.X86.intern_new_name_boundary_return
#print axioms SectorLisp.X86.intern_procedure_boundary_return
#print axioms SectorLisp.X86.intern_reader_spare_boundary_return
#print axioms SectorLisp.X86.get_object_token_atom_boundary_return
#print axioms SectorLisp.X86.get_object_atom_boundary_segmented_backward
#print axioms SectorLisp.X86.get_object_atom_boundary_reader_backward
#print axioms SectorLisp.X86.get_object_atom_reader_spare_boundary_backward
#print axioms SectorLisp.X86.reader_strict_atom_stack_observed_goal
