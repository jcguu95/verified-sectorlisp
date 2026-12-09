import SectorLisp.X86.EvalApplicationPrelude
import SectorLisp.X86.EvalApplicationObservedDispatch
import SectorLisp.X86.EvalApplicationFrames
import SectorLisp.X86.EvalApplicationRuntimeLowerFrames
import SectorLisp.X86.RuntimeChildCallEntry
import SectorLisp.X86.RuntimeStackRoom
import SectorLisp.X86.EvalApplicationDispatch
import SectorLisp.X86.EvalRuntimeApplicationDispatch
import SectorLisp.X86.EvalEvlisBridge
import SectorLisp.X86.RuntimeUniformApplicationBios
import SectorLisp.X86.EvalApplyFrames
import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.X86.EvalApplyBridge
import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.EvalRuntimeGcObservedSpare
import SectorLisp.X86.EvalApplicationEntry
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.AdmittedRuntimeGcOriginalPairKernelCheck
import SectorLisp.X86.AdmittedEvalCellPrefixKernelCheck
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedCpuGcLeafKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck

open SectorLisp.AssemblyConcrete SectorLisp.X86.ContextualFirmwareDesignDraft
open SectorLisp.X86.FirmwareAdmittedTransportDraft


namespace SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Actual JE422/CMP424/JE427 actualPrefix; the last
branch remains unrestricted and may select COND or application. -/
private theorem nonquote_first_readonly (st : State) : EvalReadOnly st (evalCond1 st) := by
  have ipFrame (before : State) (nextIp : Word) :
      EvalReadOnly before (setIp before nextIp) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact ipFrame st _

private theorem nonquote_compare_readonly (st : State) :
    EvalReadOnly (evalCond1 st) (evalCond2 st) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem nonquote_last_readonly (st : State) :
    EvalReadOnly (evalCond2 st) (evalCond3 st) := by
  unfold evalCond3
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem eval_cell_site_frame (site : EvalCellSite) (before : State) :
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).memory=before.memory ∧
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).segments=before.segments ∧
    (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before).regs .sp=before.regs .sp := by
  cases site with
  | expression => exact ⟨rfl,rfl,rfl⟩
  | operator => exact ⟨rfl,rfl,rfl⟩
  | quoteCompare => exact ⟨rfl,rfl,rfl⟩
  | arguments => exact ⟨rfl,rfl,rfl⟩
  | quoteBranch =>
    have frame := nonquote_first_readonly before
    exact ⟨frame.memory,frame.segments,congrFun frame.registers .sp⟩
  | condCompare => exact ⟨rfl,rfl,rfl⟩
  | condBranch =>
    have frame := nonquote_first_readonly before
    exact ⟨frame.memory,frame.segments,congrFun frame.registers .sp⟩

theorem eval_cell_readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  rw [memory]

theorem eval_cell_readonly_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    RuntimeCodeLoaded out := by
  intro i bound
  simpa only [memory,segments] using code i bound

/-- Three actual adjacent CPU edges retain original RAM, segments and SP.
No semantic operator identity or final branch condition is supplied. -/
theorem admitted_eval_nonquote_three_prefix {Protected : Address → Prop}
    {before : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=422)
    (notQuote : before.flags.zero=false) (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evalCond3 before) world world [] ∧
    RuntimeCodeLoaded (evalCond3 before) ∧ (evalCond3 before).regs .sp=before.regs .sp := by
  have frame1 := nonquote_first_readonly before
  have code1 : RuntimeCodeLoaded (evalCond1 before) :=
    eval_cell_readonly_code loaded frame1.memory frame1.segments
  have firstIp : (evalCond1 before).ip=424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have frame2 := nonquote_compare_readonly before
  have code2 : RuntimeCodeLoaded (evalCond2 before) :=
    eval_cell_readonly_code code1 frame2.memory frame2.segments
  have secondIp : (evalCond2 before).ip=427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  have frame3 := nonquote_last_readonly before
  have code3 : RuntimeCodeLoaded (evalCond3 before) :=
    eval_cell_readonly_code code2 frame3.memory frame3.segments
  have sp1 : (evalCond1 before).regs .sp=before.regs .sp := (congrFun frame1.registers .sp)
  have sp2 : (evalCond2 before).regs .sp=before.regs .sp := (congrFun frame2.registers .sp).trans sp1
  have sp3 : (evalCond3 before).regs .sp=before.regs .sp := (congrFun frame3.registers .sp).trans sp2
  have step1 : RuntimeCore.Step before (evalCond1 before) :=
    ⟨false,eval_cell_site_step loaded .quoteBranch entry false⟩
  have step2 : RuntimeCore.Step (evalCond1 before) (evalCond2 before) :=
    ⟨false,eval_cell_site_step code1 .condCompare firstIp false⟩
  have step3 : RuntimeCore.Step (evalCond2 before) (evalCond3 before) :=
    ⟨false,eval_cell_site_step code2 .condBranch secondIp false⟩
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((evalCond1 before).regs .sp).toNat := by
    change ¬ceiling<((evalCond1 before).regs .sp).toNat
    rw [sp1]
    exact active0
  have active2 : ¬ceiling<((evalCond2 before).regs .sp).toNat := by
    change ¬ceiling<((evalCond2 before).regs .sp).toNat
    rw [sp2]
    exact active0
  have tail0 : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      0 (evalCond3 before) (evalCond3 before) world world [] := .zero _ _
  have tail1 := AdmittedBiosPrefix.cpu active2 step3 (eval_cell_readonly_outside frame3.memory) tail0
  have tail2 := AdmittedBiosPrefix.cpu active1 step2 (eval_cell_readonly_outside frame2.memory) tail1
  have actualPrefix := AdmittedBiosPrefix.cpu active0 step1 (eval_cell_readonly_outside frame1.memory) tail2
  exact ⟨actualPrefix,code3,sp3⟩

end SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame
#print axioms SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.admitted_eval_nonquote_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCpuHeadDraft

/- SOURCE_ONLY_UNCOMPILED. Each fixed EvalCellSite consumes one actual edge
   of the original admitted observation. The loaded bytes exclude a service
   constructor; the successor and frame are extracted from that SAME trace.
   No expected endpoint/count/frame or successful child execution is input. -/

/-- All seven actual cell instructions have fixed actions. Their exact
consumed bytes identify the actual CPU successor without choosing a new AF. -/
theorem admitted_eval_cell_until_cpu_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvalCellSite)
    (entry : before.ip=BitVec.ofNat 16 (evalCellSiteOffset site))
    (active : ¬halt before)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before) ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before)
        actual world after events := by
  have consumed := fetch_runtime_prefix code (evalCellSiteOffset site) (evalCellSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have recognized := eval_cell_site_certificate site ((fetch before).drop (evalCellSiteLength site))
  rw [←consumed,List.take_append_drop] at recognized
  obtain ⟨remaining,middle,cost,step,frame,tail⟩ :=
    admitted_until_runtime_cpu_head recognized active observed
  have same := eval_cell_site_exact code site entry (ArchitectureCore.base_step_lift step)
  rw [same] at frame tail
  exact ⟨remaining,cost,frame,tail⟩

end SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head


namespace SectorLisp.X86.FirmwareAdmittedApplicationTypedEntryDraft

/- SOURCE_ONLY_UNCOMPILED. Pure entry construction from the actual dispatch
   post and original shared application resources. No raw/admitted suffix or
   child return is assumed; compatibility is supplied by the actual actualPrefix. -/

/-- The original application room and actual read-only dispatch post derive
all Evlis representation, names, spare RAM, saved words and child reserves.
This is independent of observing or assuming Evlis completion. -/
theorem runtime_application_evlis_entry_of_actual_dispatch
    {policy : AssemblyConcrete.StackPolicy} {input current : AssemblyConcrete.RuntimeEvalState}
    {before dispatch : State} {limit address evlisReserve applyReserve : Nat}
    {function arguments environment result : Ptr}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (post : EvalApplicationEntryPost input.eval before dispatch function arguments) :
    EvalApplicationEvlisPre input.eval dispatch (evalApplicationPrep4 dispatch)
      function arguments environment ∧
    RuntimeEvlisEntry input (evalApplicationPrep4 dispatch) limit evlisReserve arguments environment := by
  have dispatchParent := runtime_application_call_pre_of_dispatch parent post
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have setup := eval_application_evlis_entry dispatchParent.representation.runtime.evaluation
    post.functionWord post.argumentWord dispatchParent.environmentWord
    post.functionBound post.argumentBound dispatchParent.environmentBound
    dispatchParent.code post.entry dispatchParent.cs dispatchParent.ss floor.1
    dispatchParent.room.upper floor.2.2
  have frame := eval_application_prep_runtime_lower_frame post.entry
    dispatchParent.representation.runtime.evaluation.heap.ds dispatchParent.ss floor.1
    dispatchParent.room.upper dispatchParent.representation.spare.bounded floor.2.1
  have childRep := runtime_lower_frame_rep (output := input) dispatchParent.representation
    setup.2.1.representation rfl rfl frame
  have child := eval_application_evlis_runtime_call_entry dispatchParent childRep setup.2.1
  exact ⟨setup.2.1,child⟩


/-- Complete spare representation is derived from the same four actual stores. -/
theorem runtime_application_evlis_spare_entry_of_actual_dispatch
    {policy : AssemblyConcrete.StackPolicy} {input current : AssemblyConcrete.RuntimeEvalState}
    {before dispatch : State} {limit address evlisReserve applyReserve : Nat}
    {function arguments environment result : Ptr}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (post : EvalApplicationEntryPost input.eval before dispatch function arguments) :
    EvalApplicationEvlisPre input.eval dispatch (evalApplicationPrep4 dispatch)
      function arguments environment ∧
    RuntimeSpareRep input (evalApplicationPrep4 dispatch) limit ∧
    RuntimeEvlisEntry input (evalApplicationPrep4 dispatch) limit evlisReserve arguments environment := by
  have dispatchParent := runtime_application_call_pre_of_dispatch parent post
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have setup := eval_application_evlis_entry dispatchParent.representation.runtime.evaluation
    post.functionWord post.argumentWord dispatchParent.environmentWord
    post.functionBound post.argumentBound dispatchParent.environmentBound
    dispatchParent.code post.entry dispatchParent.cs dispatchParent.ss floor.1
    dispatchParent.room.upper floor.2.2
  have frame := eval_application_prep_runtime_lower_frame post.entry
    dispatchParent.representation.runtime.evaluation.heap.ds dispatchParent.ss floor.1
    dispatchParent.room.upper dispatchParent.representation.spare.bounded floor.2.1
  have childRep := runtime_lower_frame_rep (output := input) dispatchParent.representation
    setup.2.1.representation rfl rfl frame
  have child := eval_application_evlis_runtime_call_entry dispatchParent childRep setup.2.1
  exact ⟨setup.2.1,childRep,child⟩

end SectorLisp.X86.FirmwareAdmittedApplicationTypedEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationTypedEntryDraft.runtime_application_evlis_entry_of_actual_dispatch
#print axioms SectorLisp.X86.FirmwareAdmittedApplicationTypedEntryDraft.runtime_application_evlis_spare_entry_of_actual_dispatch



namespace SectorLisp.X86.FirmwareAdmittedApplyPrepDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. Three actual CPU edges to Apply334 only.
   Original POP peak is explicit; no Apply completion or child post is supplied. -/
private theorem add_sub_two (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bounded := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub,show (2 : Word).toNat=2 from by decide]
  omega

/-- Actual XCHG and POP are read-only; CALL writes the same consumed slot. -/
theorem eval_apply_three_adjacent_outside_frames {before : State}
    (ss : before.segments .ss=0x7c0)
    (upper : (before.regs .sp).toNat+3<32768) :
    OutsideInterpreterWriteFrame before (evalApplyPrep1 before) ∧
    OutsideInterpreterWriteFrame (evalApplyPrep1 before) (evalApplyPrep2 before) ∧
    OutsideInterpreterWriteFrame (evalApplyPrep2 before) (evalApplyPrep3 before) := by
  have frame1 : OutsideInterpreterWriteFrame before (evalApplyPrep1 before) := by
    intro point outside
    rfl
  have frame2 : OutsideInterpreterWriteFrame (evalApplyPrep1 before) (evalApplyPrep2 before) := by
    intro point outside
    rfl
  have frame3 : OutsideInterpreterWriteFrame (evalApplyPrep2 before) (evalApplyPrep3 before) := by
    intro point outside
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp+2-2))
      ((evalApplyPrep2 before).ip+BitVec.ofNat 16 3) point=before.memory point
    rw [ss,add_sub_two]
    exact boot_word_frame before.memory (before.regs .sp) _ (by omega) point outside
  exact ⟨frame1,frame2,frame3⟩

/-- XCHG435/POP436/CALL437 constructs three actual admitted CPU edges.
The actual saved-function word is read before CALL writes return440 into
that same slot. No Apply result, CPU step or write frame is a hypothesis. -/
theorem admitted_apply_prep_three_prefix {Protected : Address → Prop}
    {before : State} {heap : Heap} {next ceiling : Nat} (world : BiosWorld)
    (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=435)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      3 before (evalApplyPrep3 before) world world [] ∧
    FullCore.Steps 3 before (evalApplyPrep3 before) ∧
    RuntimeCore.Steps 3 before (evalApplyPrep3 before) ∧
    MachineHeap (evalApplyPrep3 before) heap next ∧
    RuntimeCodeLoaded (evalApplyPrep3 before) ∧ (evalApplyPrep3 before).ip=334 ∧
    (evalApplyPrep3 before).regs .sp=before.regs .sp ∧
    loadWord (evalApplyPrep3 before) .ss ((evalApplyPrep3 before).regs .sp)=440 := by
  have code1 : RuntimeCodeLoaded (evalApplyPrep1 before) := code
  have code2 : RuntimeCodeLoaded (evalApplyPrep2 before) := code1
  have sp1 : (evalApplyPrep1 before).regs .sp=before.regs .sp := rfl
  have sp2 : (evalApplyPrep2 before).regs .sp=before.regs .sp+2 := rfl
  have nat2 : ((evalApplyPrep2 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [sp2]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have wordBound := (before.regs .sp).isLt
    omega
  have layout : StackWordLayout (evalApplyPrep2 before) ((evalApplyPrep2 before).regs .sp-2) := by
    refine ⟨cs,ss,?_,?_⟩
    · rw [sp2,add_sub_two]
      exact lower
    · rw [sp2,add_sub_two]
      omega
  have code3 := call_runtime_loaded code2 layout (BitVec.ofNat 16 65430) 3
  have ip1 : (evalApplyPrep1 before).ip=436 := by
    change before.ip+1=436
    rw [entry]
    rfl
  have ip2 : (evalApplyPrep2 before).ip=437 := by
    change (evalApplyPrep1 before).ip+1=437
    rw [ip1]
    rfl
  have ip3 : (evalApplyPrep3 before).ip=334 := by
    change (evalApplyPrep2 before).ip+BitVec.ofNat 16 3+BitVec.ofNat 16 65430=334
    rw [ip2]
    decide
  have full1 : FullCore.step before=some (evalApplyPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .si)) (length := 1)
      code 435 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full2 : FullCore.step (evalApplyPrep1 before)=some (evalApplyPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .ax)) (length := 1)
      code1 436 1 ip1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full3 : FullCore.step (evalApplyPrep2 before)=some (evalApplyPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65430))) (length := 3)
      code2 437 3 ip2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 3 before (evalApplyPrep3 before) :=
    .succ full1 (.succ full2 (.succ full3 (.zero _)))
  have runtime := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have step1 : RuntimeCore.Step before (evalApplyPrep1 before) :=
    ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices full1 false)⟩
  have step2 : RuntimeCore.Step (evalApplyPrep1 before) (evalApplyPrep2 before) :=
    ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices full2 false)⟩
  have step3 : RuntimeCore.Step (evalApplyPrep2 before) (evalApplyPrep3 before) :=
    ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices full3 false)⟩
  obtain ⟨frame1,frame2,frame3⟩ := eval_apply_three_adjacent_outside_frames ss upper
  have active1 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active2 : ¬ceiling<((evalApplyPrep1 before).regs .sp).toNat := by rw [sp1]; omega
  have active3 : ¬ceiling<((evalApplyPrep2 before).regs .sp).toNat := by rw [nat2]; omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      3 before (evalApplyPrep3 before) world world [] :=
    .cpu active1 step1 frame1 (.cpu active2 step2 frame2 (.cpu active3 step3 frame3 (.zero _ _)))
  have originalExecution := eval_apply_prep_execution rep code entry cs ss lower upper
  exact ⟨actualPrefix,full,runtime,originalExecution.2.2.1,code3,ip3,
    (eval_apply_prep_frame before).2.2.1,eval_apply_prep_return entry⟩

end SectorLisp.X86.FirmwareAdmittedApplyPrepDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrepDraft.eval_apply_three_adjacent_outside_frames
#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrepDraft.admitted_apply_prep_three_prefix



namespace SectorLisp.X86.FirmwareAdmittedApplicationPrepFrameDraft

open ContextualFirmwareDesignDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. Actual setup429..432 saves DX/CX/AX and435.
   Each frame uses the current source memory and actual store value, never a
   final-memory oracle. Original lower520/upper/SSboot supply all no-wrap. -/
private theorem decrement_nat (word : Word) (lower : 2≤word.toNat) :
    (word-2).toNat=word.toNat-2 := by
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  simpa only [←two] using word_decrement_toNat word 2 lower

private theorem push_outside {st : State} (source : Operand)
    (ss : st.segments .ss=0x7c0) (lower : 2≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame st (execute (.push source) 1 st) := by
  have offset := decrement_nat (st.regs .sp) lower
  intro point outside
  change write16 st.memory (physical (st.segments .ss) (st.regs .sp-2))
    (if source=.reg .sp then st.regs .sp-2 else readOperand st source) point=st.memory point
  rw [ss]
  exact boot_word_frame st.memory (st.regs .sp-2)
    (if source=.reg .sp then st.regs .sp-2 else readOperand st source)
    (by rw [offset]; omega) point outside

private theorem call_outside {st : State} (displacement : Word)
    (ss : st.segments .ss=0x7c0) (lower : 2≤(st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame st (execute (.callRelative displacement) 3 st) := by
  have offset := decrement_nat (st.regs .sp) lower
  intro point outside
  change write16 st.memory (physical (st.segments .ss) (st.regs .sp-2))
    (st.ip+3) point=st.memory point
  rw [ss]
  exact boot_word_frame st.memory (st.regs .sp-2) (st.ip+3)
    (by rw [offset]; omega) point outside

theorem eval_application_four_adjacent_frames {before : State}
    (entry : before.ip=429) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (evalApplicationPrep1 before) ∧
    OutsideInterpreterWriteFrame (evalApplicationPrep1 before) (evalApplicationPrep2 before) ∧
    OutsideInterpreterWriteFrame (evalApplicationPrep2 before) (evalApplicationPrep3 before) ∧
    OutsideInterpreterWriteFrame (evalApplicationPrep3 before) (evalApplicationPrep4 before) ∧
    ((evalApplicationPrep1 before).regs .sp).toNat=(before.regs .sp).toNat-2 ∧
    ((evalApplicationPrep2 before).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
    ((evalApplicationPrep3 before).regs .sp).toNat=(before.regs .sp).toNat-6 ∧
    ((evalApplicationPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-8 ∧
    (evalApplicationPrep4 before).regs .sp=before.regs .sp-2-2-2-2 ∧
    loadWord (evalApplicationPrep4 before) .ss ((evalApplicationPrep4 before).regs .sp)=435 := by
  have firstSp : (evalApplicationPrep1 before).regs .sp=before.regs .sp-2 := rfl
  have secondSp : (evalApplicationPrep2 before).regs .sp=(evalApplicationPrep1 before).regs .sp-2 := rfl
  have thirdSp : (evalApplicationPrep3 before).regs .sp=(evalApplicationPrep2 before).regs .sp-2 := rfl
  have fourthSp : (evalApplicationPrep4 before).regs .sp=(evalApplicationPrep3 before).regs .sp-2 := rfl
  have firstNat : ((evalApplicationPrep1 before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [firstSp,decrement_nat _ (by omega)]
  have secondNat : ((evalApplicationPrep2 before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [secondSp,decrement_nat _ (by rw [firstNat]; omega),firstNat]
    omega
  have thirdNat : ((evalApplicationPrep3 before).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [thirdSp,decrement_nat _ (by rw [secondNat]; omega),secondNat]
    omega
  have fourthNat : ((evalApplicationPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-8 := by
    rw [fourthSp,decrement_nat _ (by rw [thirdNat]; omega),thirdNat]
    omega
  have firstFrame := push_outside (.reg .dx) ss (by omega) upper
  have secondFrame := push_outside (st := evalApplicationPrep1 before) (.reg .cx) ss
    (by rw [firstNat]; omega) (by rw [firstNat]; omega)
  have thirdFrame := push_outside (st := evalApplicationPrep2 before) (.reg .ax) ss
    (by rw [secondNat]; omega) (by rw [secondNat]; omega)
  have fourthFrame := call_outside (st := evalApplicationPrep3 before) (BitVec.ofNat 16 65324) ss
    (by rw [thirdNat]; omega) (by rw [thirdNat]; omega)
  exact ⟨firstFrame,secondFrame,thirdFrame,fourthFrame,firstNat,secondNat,thirdNat,fourthNat,
    (eval_application_prep_frame before).1,eval_application_prep_return entry⟩

end SectorLisp.X86.FirmwareAdmittedApplicationPrepFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationPrepFrameDraft.eval_application_four_adjacent_frames


namespace SectorLisp.X86.FirmwareAdmittedApplicationGcResourceDraft

open ContextualFirmwareDesignDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Resource-only extraction from the
original application contract and actual two-child GC precondition. No GC
trace, output machine, success hypothesis or chosen value is supplied. -/
theorem runtime_application_actual_gc_resources
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before gcEntry : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeCallPre input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (pre : EvalApplicationGcPre input.eval current.eval before gcEntry result environment)
    (gcRep : RuntimeSpareRep current gcEntry limit)
    (currentInvariant : RuntimeRecursiveInvariant current)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192) :
    ∃ v : Value, Represents current.eval.data.heap result v ∧
      512+4*(v.depth+1)≤(gcEntry.regs .sp).toNat ∧
      (gcEntry.regs .sp).toNat+5<32768 ∧ current.eval.data.next+v.cells<8192 ∧
      (∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
        symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr) ∧
      current.finish+1≤(gcEntry.regs .sp).toNat-4*(v.depth+1) ∧
      limit+1≤(gcEntry.regs .sp).toNat-4*(v.depth+1) ∧
      520≤(before.regs .sp).toNat ∧
      (gcEntry.regs .sp).toNat=(before.regs .sp).toNat-4 := by
  obtain ⟨gcReserve,certificate,within⟩ := fits
  obtain ⟨v,value,equal⟩ := certificate
  have localBudget : 4*(v.depth+1)≤policy.gcReserve current result := by
    rw [←equal]
    exact within
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have covered : 4+4*(v.depth+1)≤
      AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve :=
    Nat.le_trans (Nat.add_le_add_left localBudget 4) bounds.2.2.2
  have floor := runtime_stack_room_prefix_floor parent.room (used := 8) (by omega)
  have firstNat : (before.regs .sp-2).toNat=
      (before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : (before.regs .sp-2-2).toNat=
      (before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2
      (by rw [firstNat]; have lower := floor.1; omega)
  have gcStack : (gcEntry.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [pre.stack,secondNat,firstNat]
    omega
  have actualLower : 512+4*(v.depth+1)≤(gcEntry.regs .sp).toNat := by
    rw [gcStack]
    exact AssemblyConcrete.stack_reserve_child_lower covered parent.room.lower
  have actualSpare : limit+1≤(gcEntry.regs .sp).toNat-4*(v.depth+1) := by
    rw [gcStack]
    exact AssemblyConcrete.stack_reserve_child_frontier covered parent.room.lower parent.room.spare
  have actualUpper : (gcEntry.regs .sp).toNat+5<32768 := by
    rw [gcStack]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have currentAtomic : current.eval.atomicFields=input.eval.atomicFields :=
    (AssemblyConcrete.apply_atomic_fields applyRun).trans (AssemblyConcrete.evlis_atomic_fields evlisRun)
  have initialAtomic := runtime_rep_atomic_below parent.representation.runtime
  have fields : ∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr := by
    intro symbol car cdr found
    have byteBound := currentInvariant.fieldsBefore symbol car cdr found
    have original : input.eval.atomicFields symbol=some (car,cdr) := by
      rw [←currentAtomic]
      exact found
    have old := initialAtomic symbol car cdr original
    exact ⟨by omega,old.1,old.2⟩
  have nameFloor : current.finish+1≤(gcEntry.regs .sp).toNat-4*(v.depth+1) := by
    have ordered := gcRep.spare.ordered
    omega
  exact ⟨v,value,actualLower,actualUpper,capacity v value,fields,nameFloor,actualSpare,floor.1,gcStack⟩

end SectorLisp.X86.FirmwareAdmittedApplicationGcResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationGcResourceDraft.runtime_application_actual_gc_resources


namespace SectorLisp.X86.FirmwareAdmittedApplicationTypedApplyDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies real application
resources, Evlis semantics, actual returned post and Apply entry providers.
Original six-result declaration and proof retained byte-exact; the wrapper
exports its already-derived full spare representation. No Apply success input. -/

theorem runtime_application_apply_entry_of_actual_evlis_return
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before returned : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents : List BiosEvent}
    (parent : RuntimeCallPre input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (returnedPost : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment)
    (returnedRep : RuntimeSpareRep middle returned limit) :
    EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next ∧
    RuntimeApplyEntry middle (evalApplyPrep3 returned) limit applyReserve function values environment ∧
    (returned.regs .sp).toNat=(before.regs .sp).toNat-6 ∧
    512≤(returned.regs .sp).toNat ∧ (returned.regs .sp).toNat+3<32768 ∧
    (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 8) (by omega)
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; have lower := floor.1; omega)
  have thirdNat : (before.regs .sp-2-2-2).toNat=(before.regs .sp-2-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2-2) 2 (by rw [secondNat,firstNat]; have lower := floor.1; omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [returnedPost.stack,thirdNat,secondNat,firstNat]
    omega
  have returnedCs := (congrFun returnedPost.segments .cs).trans parent.cs
  have returnedSs := (congrFun returnedPost.segments .ss).trans parent.ss
  have returnedLower : 512≤(returned.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedUpper : (returned.regs .sp).toNat+5<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    omega
  have actualBound : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have atomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat := by
    intro symbol car cdr found
    rw [AssemblyConcrete.evlis_atomic_fields evlisRun] at found
    have separate := floor.2.2 symbol car cdr found
    rw [returnedNat]
    omega
  have setup := eval_apply_entry returnedPost.representation returnedPost.savedFunction returnedPost.valuesWord
    returnedPost.environmentWord returnedPost.functionBound returnedPost.valuesBound returnedPost.environmentBound
    returnedPost.savedMark returnedPost.savedEnvironment returnedPost.code returnedPost.entry
    returnedCs returnedSs returnedLower returnedUpper atomicBelow
  have applyFloor : limit<(returned.regs .sp).toNat := by
    rw [returnedNat]
    have separate := floor.2.1
    omega
  have frame := eval_apply_prep_runtime_lower_frame returnedPost.entry returnedRep.runtime.evaluation.heap.ds
    returnedSs returnedLower (by omega) returnedRep.spare.bounded applyFloor
  have childRep := runtime_lower_frame_rep (output := middle) returnedRep setup.2.1.representation rfl rfl frame
  have child := application_apply_post_runtime_call_entry parent evlisRun childRep returnedPost setup.2.1
  exact ⟨setup.2.1,child,returnedNat,returnedLower,by omega,actualBound⟩

theorem runtime_application_apply_spare_entry_of_actual_evlis_return
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before returned : State}
    {limit evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents : List BiosEvent}
    (parent : RuntimeCallPre input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (returnedPost : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment)
    (returnedRep : RuntimeSpareRep middle returned limit) :
    EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next ∧
    RuntimeSpareRep middle (evalApplyPrep3 returned) limit ∧
    RuntimeApplyEntry middle (evalApplyPrep3 returned) limit applyReserve function values environment ∧
    (returned.regs .sp).toNat=(before.regs .sp).toNat-6 ∧
    512≤(returned.regs .sp).toNat ∧ (returned.regs .sp).toNat+3<32768 ∧
    (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
  obtain ⟨pre,child,returnedNat,lower,upper,peak⟩ :=
    runtime_application_apply_entry_of_actual_evlis_return parent evlisRun returnedPost returnedRep
  exact ⟨pre,child.representation,child,returnedNat,lower,upper,peak⟩

end SectorLisp.X86.FirmwareAdmittedApplicationTypedApplyDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationTypedApplyDraft.runtime_application_apply_entry_of_actual_evlis_return
#print axioms SectorLisp.X86.FirmwareAdmittedApplicationTypedApplyDraft.runtime_application_apply_spare_entry_of_actual_evlis_return


namespace SectorLisp.X86.FirmwareAdmittedEvalNonQuoteObservedDraft

open ContextualFirmwareDesignDraft

/- NONIMPORT SOURCE ONLY: uses the exact fixed EvalCell CPU-head and public
nonQUOTE frame/code helpers. The original admitted observation is retained;
no raw suffix is lifted and the last conditional branch stays unrestricted. -/
theorem admitted_eval_nonquote_three_observed_suffix {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before actual : State} {ceiling : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 422)
    (notQuote : before.flags.zero = false) (bounded : (before.regs .sp).toNat ≤ ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat ≤ ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining : Nat, count = 3+remaining ∧
      AdmittedBiosUntil Protected halt remaining (evalCond3 before) actual world after events ∧
      RuntimeCodeLoaded (evalCond3 before) ∧ EvalReadOnly before (evalCond3 before) := by
  have frame1 := FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame .quoteBranch before
  have code1 : RuntimeCodeLoaded (evalCond1 before) :=
    FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code loaded frame1.1 frame1.2.1
  have firstIp : (evalCond1 before).ip = 424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have frame2 := FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame .condCompare (evalCond1 before)
  have code2 : RuntimeCodeLoaded (evalCond2 before) :=
    FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code1 frame2.1 frame2.2.1
  have secondIp : (evalCond2 before).ip = 427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  have sp1 : (evalCond1 before).regs .sp = before.regs .sp := frame1.2.2
  have sp2 : (evalCond2 before).regs .sp = before.regs .sp := frame2.2.2.trans sp1
  have active0 : ¬halt before := excluded before bounded
  have active1 : ¬halt (evalCond1 before) := excluded _ (by rw [sp1]; exact bounded)
  have active2 : ¬halt (evalCond2 before) := excluded _ (by rw [sp2]; exact bounded)
  obtain ⟨count1,cost1,outside1,tail1⟩ :=
    FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
      loaded .quoteBranch entry active0 observed
  change AdmittedBiosUntil Protected halt count1 (evalCond1 before) actual world after events at tail1
  obtain ⟨count2,cost2,outside2,tail2⟩ :=
    FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
      code1 .condCompare firstIp active1 tail1
  change AdmittedBiosUntil Protected halt count2 (evalCond2 before) actual world after events at tail2
  obtain ⟨remaining,cost3,outside3,tail3⟩ :=
    FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
      code2 .condBranch secondIp active2 tail2
  change AdmittedBiosUntil Protected halt remaining (evalCond3 before) actual world after events at tail3
  have finalFrame : EvalReadOnly before (evalCond3 before) := eval_cond_tail_frame before
  have finalCode : RuntimeCodeLoaded (evalCond3 before) :=
    FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code loaded finalFrame.memory finalFrame.segments
  exact ⟨remaining,(by omega),tail3,finalCode,finalFrame⟩

end SectorLisp.X86.FirmwareAdmittedEvalNonQuoteObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalNonQuoteObservedDraft.admitted_eval_nonquote_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedEvalCellObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY. Host supplies generic134, actual-head81 and
nonQUOTE85 components. TEST auxiliary is extracted from this SAME trace. -/
theorem admitted_eval_cell_header7_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before actual : State} {address ceiling count : Nat}
    {function arguments : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (function,arguments))
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before)
    (entry : before.ip=409) (bounded : (before.regs .sp).toNat≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=7+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        7 before (evalCell4 (evalCellDispatch auxiliary before)) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evalCell4 (evalCellDispatch auxiliary before)) actual world after events ∧
      Compatible (evalCell4 (evalCellDispatch auxiliary before)) world ∧
      RuntimeCore.Steps 7 before (evalCell4 (evalCellDispatch auxiliary before)) ∧
      EvalCellHeaderPost semantic (evalCellDispatch auxiliary before)
        (evalCell4 (evalCellDispatch auxiliary before)) function arguments ∧
      (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := by
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  obtain ⟨auxiliary,remaining1,cost1,outside1,tail1⟩ := SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
    (next := fun choice => evalAtomTest choice before)
    (fun choice => eval_atom_site_step code .test entry choice) active0 run
  obtain ⟨actualPrefix,runtime,headerPost,sp7⟩ :=
    SectorLisp.X86.FirmwareAdmittedEvalCellHeaderDraft.admitted_eval_cell_header_seven_prefix
      world auxiliary rep cell expressionWord forward code entry bounded
  have high := eval_cell_word_high rep.heap cell expressionWord
  have flags := eval_cell_test_flags auxiliary high
  have testFrame := eval_atom_test_frame auxiliary before
  have zeroFrame := eval_atom_zero_frame auxiliary before
  have dispatch := eval_cell_dispatch_steps code entry high auxiliary
  have code1 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code testFrame.memory testFrame.segments
  have code2 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code zeroFrame.memory zeroFrame.segments
  have code3 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code dispatch.2.2.memory dispatch.2.2.segments
  have ip1 := eval_atom_test_ip auxiliary entry
  have ip2 : (evalAtomZero auxiliary before).ip=413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  have headerIps : (evalCell1 (evalCellDispatch auxiliary before)).ip=416 ∧
      (evalCell2 (evalCellDispatch auxiliary before)).ip=417 ∧
      (evalCell3 (evalCellDispatch auxiliary before)).ip=420 := by
    eval_cell_simp
    rw [dispatch.2.1]
    decide
  have frame4 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame .expression (evalCellDispatch auxiliary before)
  have code4 : RuntimeCodeLoaded (evalCell1 (evalCellDispatch auxiliary before)) := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code3 frame4.1 frame4.2.1
  have frame5 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame .operator (evalCell1 (evalCellDispatch auxiliary before))
  have code5 : RuntimeCodeLoaded (evalCell2 (evalCellDispatch auxiliary before)) := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code4 frame5.1 frame5.2.1
  have frame6 := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame .quoteCompare (evalCell2 (evalCellDispatch auxiliary before))
  have code6 : RuntimeCodeLoaded (evalCell3 (evalCellDispatch auxiliary before)) := SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_readonly_code code5 frame6.1 frame6.2.1
  have sp1 : (evalAtomTest auxiliary before).regs .sp=before.regs .sp :=
    congrFun testFrame.registers .sp
  have sp2 : (evalAtomZero auxiliary before).regs .sp=before.regs .sp :=
    congrFun zeroFrame.registers .sp
  have sp3 : (evalCellDispatch auxiliary before).regs .sp=before.regs .sp :=
    congrFun dispatch.2.2.registers .sp
  have sp4 : (evalCell1 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame4.2.2.trans sp3
  have sp5 : (evalCell2 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame5.2.2.trans sp4
  have sp6 : (evalCell3 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp := frame6.2.2.trans sp5
  have certificate2 : ∀ choice, RuntimeCore.stepWithAuxiliary choice (evalAtomTest auxiliary before)=
      some (evalAtomZero auxiliary before) := by
    intro choice
    have consumed := eval_atom_site_step code1 .nilBranch ip1 choice
    rw [eval_atom_base_action .nilBranch (by decide) (evalAtomTest auxiliary before) choice] at consumed
    exact consumed
  have active1 : ¬ceiling<((evalAtomTest auxiliary before).regs .sp).toNat := by
    rw [sp1]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨choice2,remaining2,cost2,outside2,tail2⟩ := SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
    (next := fun _ => (evalAtomZero auxiliary before)) certificate2 active1 tail1
  have certificate3 : ∀ choice, RuntimeCore.stepWithAuxiliary choice (evalAtomZero auxiliary before)=
      some (evalCellDispatch auxiliary before) := by
    intro choice
    have consumed := eval_atom_site_step code2 .symbolBranch ip2 choice
    rw [eval_atom_base_action .symbolBranch (by decide) (evalAtomZero auxiliary before) choice] at consumed
    exact consumed
  have active2 : ¬ceiling<((evalAtomZero auxiliary before).regs .sp).toNat := by
    rw [sp2]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨choice3,remaining3,cost3,outside3,tail3⟩ := SectorLisp.X86.FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
    (next := fun _ => (evalCellDispatch auxiliary before)) certificate3 active2 tail2
  have active3 : ¬ceiling<((evalCellDispatch auxiliary before).regs .sp).toNat := by
    rw [sp3]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨remaining4,cost4,outside4,tail4⟩ :=
    SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head code3 .expression dispatch.2.1 active3 tail3
  have active4 : ¬ceiling<((evalCell1 (evalCellDispatch auxiliary before)).regs .sp).toNat := by
    rw [sp4]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨remaining5,cost5,outside5,tail5⟩ :=
    SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head code4 .operator headerIps.1 active4 tail4
  have active5 : ¬ceiling<((evalCell2 (evalCellDispatch auxiliary before)).regs .sp).toNat := by
    rw [sp5]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨remaining6,cost6,outside6,tail6⟩ :=
    SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head code5 .quoteCompare headerIps.2.1 active5 tail5
  have active6 : ¬ceiling<((evalCell3 (evalCellDispatch auxiliary before)).regs .sp).toNat := by
    rw [sp6]
    exact Nat.not_lt_of_ge bounded
  obtain ⟨remaining7,cost7,outside7,tail7⟩ :=
    SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head code6 .arguments headerIps.2.2 active6 tail6
  have cost : count=7+remaining7 := by omega
  exact ⟨auxiliary,remaining7,cost,actualPrefix,tail7,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,runtime,headerPost,sp7⟩


end SectorLisp.X86.FirmwareAdmittedEvalCellObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalCellObservedDraft.admitted_eval_cell_header7_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedApplyPrepObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies actual Apply3 prefix122
   and owner-verified FullCore head/suffix provider. Same observed run only. -/
theorem admitted_apply_prep_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before actual : State} {heap : Heap} {next ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=435)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        3 before (evalApplyPrep3 before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evalApplyPrep3 before) actual world after events ∧
      Compatible (evalApplyPrep3 before) world ∧
      FullCore.Steps 3 before (evalApplyPrep3 before) ∧
      RuntimeCore.Steps 3 before (evalApplyPrep3 before) ∧
      MachineHeap (evalApplyPrep3 before) heap next ∧ RuntimeCodeLoaded (evalApplyPrep3 before) ∧
      (evalApplyPrep3 before).ip=334 ∧ (evalApplyPrep3 before).regs .sp=before.regs .sp ∧
      loadWord (evalApplyPrep3 before) .ss ((evalApplyPrep3 before).regs .sp)=440 := by
  obtain ⟨actualPrefix,full,runtime,heapOut,codeOut,ip,stack,returnWord⟩ :=
    FirmwareAdmittedApplyPrepDraft.admitted_apply_prep_three_prefix
      (Protected := Protected) (ceiling := ceiling) world rep code entry cs ss lower upper bounded
  obtain ⟨remaining,cost,suffix⟩ :=
    FirmwareAdmittedFullCpuHeadDraft.admitted_full_prefix_suffix full actualPrefix run
  exact ⟨remaining,cost,actualPrefix,suffix,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,
    full,runtime,heapOut,codeOut,ip,stack,returnWord⟩

end SectorLisp.X86.FirmwareAdmittedApplyPrepObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyPrepObservedDraft.admitted_apply_prep_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedApplicationPrepPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedApplicationPrepFrameDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies real
   EvalApplicationPrelude, AdmittedTraceCutKernelCheck and A's frames81.
   Actual DX/CX/AX stores and CALL432 produce Evlis223; no callee post is input. -/
theorem admitted_eval_application_four_prefix {Protected : Address → Prop}
    {before : State} {heap : Heap} {next ceiling : Nat} (world : BiosWorld)
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=429) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 before (evalApplicationPrep4 before) world world [] ∧
    FullCore.Steps 4 before (evalApplicationPrep4 before) ∧
    RuntimeCore.Steps 4 before (evalApplicationPrep4 before) ∧
    MachineHeap (evalApplicationPrep4 before) heap next ∧ RuntimeCodeLoaded (evalApplicationPrep4 before) ∧
    (evalApplicationPrep4 before).ip=223 ∧
    (evalApplicationPrep4 before).regs .sp=before.regs .sp-2-2-2-2 ∧
    ((evalApplicationPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-8 ∧
    loadWord (evalApplicationPrep4 before) .ss ((evalApplicationPrep4 before).regs .sp)=435 := by
  obtain ⟨frame0,frame1,frame2,frame3,sp1Nat,sp2Nat,sp3Nat,sp4Nat,stack,returnWord⟩ :=
    eval_application_four_adjacent_frames entry ss lower upper
  have original := eval_application_prep_execution rep code entry cs ss lower upper
  have layout0 : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have code1 := push_runtime_loaded code layout0 (.reg .dx) 1
  have layout1 : StackWordLayout (evalApplicationPrep1 before) ((evalApplicationPrep1 before).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep1 before) cs ss 2
      (by rw [sp1Nat]; omega) (by rw [sp1Nat]; omega)
  have code2 := push_runtime_loaded code1 layout1 (.reg .cx) 1
  have layout2 : StackWordLayout (evalApplicationPrep2 before) ((evalApplicationPrep2 before).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep2 before) cs ss 2
      (by rw [sp2Nat]; omega) (by rw [sp2Nat]; omega)
  have code3 := push_runtime_loaded code2 layout2 (.reg .ax) 1
  have ips : (evalApplicationPrep1 before).ip=430 ∧ (evalApplicationPrep2 before).ip=431 ∧
      (evalApplicationPrep3 before).ip=432 := by
    eval_application_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evalApplicationPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .dx)))
      (length := 1) code 429 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evalApplicationPrep1 before)=some (evalApplicationPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .cx)))
      (length := 1) code1 430 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evalApplicationPrep2 before)=some (evalApplicationPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax)))
      (length := 1) code2 431 1 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (evalApplicationPrep3 before)=some (evalApplicationPrep4 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65324)))
      (length := 3) code3 432 3 ips.2.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((evalApplicationPrep1 before).regs .sp).toNat := by
    rw [sp1Nat]
    omega
  have active2 : ¬ceiling<((evalApplicationPrep2 before).regs .sp).toNat := by
    rw [sp2Nat]
    omega
  have active3 : ¬ceiling<((evalApplicationPrep3 before).regs .sp).toNat := by
    rw [sp3Nat]
    omega
  have lift : ∀ {st out : State}, FullCore.step st=some out → RuntimeCore.Step st out := by
    intro st out step
    exact ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices step false)⟩
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 before (evalApplicationPrep4 before) world world [] :=
    .cpu active0 (lift first) frame0 (.cpu active1 (lift second) frame1
      (.cpu active2 (lift third) frame2 (.cpu active3 (lift fourth) frame3 (.zero _ _))))
  have runtime : RuntimeCore.Steps 4 before (evalApplicationPrep4 before) :=
    .succ (lift first) (.succ (lift second) (.succ (lift third) (.succ (lift fourth) (.zero _))))
  exact ⟨actualPrefix,original.1,runtime,original.2.2.1,original.2.2.2.1,
    original.2.2.2.2.1,stack,sp4Nat,returnWord⟩

end SectorLisp.X86.FirmwareAdmittedApplicationPrepPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationPrepPrefixDraft.admitted_eval_application_four_prefix


namespace SectorLisp.X86.FirmwareAdmittedApplicationApplyStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplyPrepDraft FirmwareAdmittedApplicationTypedApplyDraft
open FirmwareAdmittedFullCpuHeadDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original seven-result stage:
actual returned Evlis post plus original application resources derive all
bounds and typed Apply input. Genuine prefix3 supplies Full3; verified
FullCoreV2 consumes the same original observed suffix. No Apply success input. -/

theorem admitted_application_apply_stage_of_actual_evlis_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before returned actual : State}
    {limit evlisReserve applyReserve count : Nat} {function arguments environment values result : Ptr}
    {firstEvents events : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeCallPre input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (returnedPost : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment)
    (returnedRep : RuntimeSpareRep middle returned limit)
    (initial : Compatible returned middle.eval.world)
    (run : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      count returned actual middle.eval.world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      AdmittedBiosPrefix Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        3 returned (evalApplyPrep3 returned) middle.eval.world middle.eval.world [] ∧
      EvalApplyPre middle.eval returned (evalApplyPrep3 returned)
        function values environment input.eval.data.next ∧
      RuntimeApplyEntry middle (evalApplyPrep3 returned) limit applyReserve function values environment ∧
      Compatible (evalApplyPrep3 returned) middle.eval.world ∧
      AdmittedBiosUntil Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        remaining (evalApplyPrep3 returned) actual middle.eval.world after events ∧
      (evalApplyPrep3 returned).regs .sp=returned.regs .sp := by
  obtain ⟨setup,childEntry,returnedNat,lower,upper,bounded⟩ :=
    runtime_application_apply_entry_of_actual_evlis_return parent evlisRun returnedPost returnedRep
  have returnedCs := (congrFun returnedPost.segments .cs).trans parent.cs
  have returnedSs := (congrFun returnedPost.segments .ss).trans parent.ss
  obtain ⟨actualPrefix,full,runtime,heap,codeOut,ip,stack,returnWord⟩ :=
    admitted_apply_prep_three_prefix (ceiling := (before.regs .sp).toNat)
      middle.eval.world returnedRep.runtime.evaluation.heap returnedPost.code returnedPost.entry
      returnedCs returnedSs lower upper bounded
  have compatible := AdmittedBiosPrefix.compatible transport actualPrefix initial
  obtain ⟨remaining,cost,suffix⟩ := admitted_full_prefix_suffix full actualPrefix run
  exact ⟨remaining,cost,actualPrefix,setup,childEntry,compatible,suffix,stack⟩

end SectorLisp.X86.FirmwareAdmittedApplicationApplyStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationApplyStageDraft.admitted_application_apply_stage_of_actual_evlis_return


namespace SectorLisp.X86.FirmwareAdmittedApplicationDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original dispatch10 statement.
   GenericObserved7 supplies the actual TEST auxiliary and same suffix;
   NonQuoteObserved3 consumes that suffix. No CPU-head reconstruction. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_application_dispatch10_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before actual : State} {address ceiling count : Nat}
    {function arguments : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before)
    (entry : before.ip=409) (bounded : (before.regs .sp).toNat≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=10+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        10 before (evalCondRun auxiliary before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evalCondRun auxiliary before) actual world after events ∧
      Compatible (evalCondRun auxiliary before) world ∧
      RuntimeCore.Steps 10 before (evalCondRun auxiliary before) ∧
      EvalApplicationEntryPost semantic before (evalCondRun auxiliary before) function arguments := by
  obtain ⟨auxiliary,headRemaining,headCost,headPrefix,headSuffix,headCompatible,headRuntime,header,headSp⟩ :=
    FirmwareAdmittedEvalCellObservedDraft.admitted_eval_cell_header7_observed_suffix
      transport initial rep cell expressionWord forward code entry bounded run
  have high := eval_cell_word_high rep.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps code entry high auxiliary
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceWord : (evalCellDispatch auxiliary before).regs .ax=encodePtr (.cell address) :=
    (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have words := assembly_fetch_words sourceRep cell
  have notQuoteWord : encodePtr function≠BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective rep.heap.capacity header.functionBound
      (show PtrInHeap semantic.data.next (.atom 12) from by change 12<32768; decide)
    simpa only [encodePtr] using equal
  have quoteFlag : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12)==0)=false
    rw [sourceWord,words.2.1]
    exact eval_subtract_beq_zero_false notQuoteWord
  have branchBound : ((evalCell4 (evalCellDispatch auxiliary before)).regs .sp).toNat≤ceiling := by
    rw [headSp]
    exact bounded
  obtain ⟨remaining,branchCost,last,branchCode,branchFrame⟩ :=
    FirmwareAdmittedEvalNonQuoteObservedDraft.admitted_eval_nonquote_three_observed_suffix
      (ceiling := ceiling) header.code header.entry quoteFlag branchBound
      (fun current bound => Nat.not_lt_of_ge bound) headSuffix
  obtain ⟨branchPrefix,finalCode,branchSp⟩ :=
    FirmwareAdmittedEvalNonQuoteDraft.admitted_eval_nonquote_three_prefix world
      header.code header.entry quoteFlag branchBound
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      10 before (evalCondRun auxiliary before) world world [] := by
    simpa only [evalCondRun,List.nil_append] using AdmittedBiosPrefix.append_prefix headPrefix branchPrefix
  have runtime : RuntimeCore.Steps 10 before (evalCondRun auxiliary before) :=
    runtime_append headRuntime (eval_nonquote_branch_runtime header.code header.entry quoteFlag)
  have post := (eval_application_dispatch_execution rep cell notQuote notCond expressionWord
    forward code entry auxiliary).2.1
  have suffix : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      remaining (evalCondRun auxiliary before) actual world after events := by
    simpa only [evalCondRun] using last
  exact ⟨auxiliary,remaining,by omega,actualPrefix,suffix,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,runtime,post⟩

end SectorLisp.X86.FirmwareAdmittedApplicationDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationDispatchDraft.admitted_application_dispatch10_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedApplicationPrepObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Host supplies genuine application-prefix86 and
   preferred FullCore-head/suffix66 (three-token alpha version r1465-root).
   Original setup bounds construct the real actualPrefix; only the SAME run is consumed. -/
theorem admitted_eval_application_four_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before actual : State} {heap : Heap} {next ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=429)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ remaining : Nat, count=4+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        4 before (evalApplicationPrep4 before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evalApplicationPrep4 before) actual world after events ∧
      Compatible (evalApplicationPrep4 before) world ∧ MachineHeap (evalApplicationPrep4 before) heap next ∧
      RuntimeCodeLoaded (evalApplicationPrep4 before) ∧ (evalApplicationPrep4 before).ip=223 ∧
      (evalApplicationPrep4 before).regs .sp=before.regs .sp-2-2-2-2 ∧
      ((evalApplicationPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-8 ∧
      loadWord (evalApplicationPrep4 before) .ss ((evalApplicationPrep4 before).regs .sp)=435 ∧
      FullCore.Steps 4 before (evalApplicationPrep4 before) ∧ RuntimeCore.Steps 4 before (evalApplicationPrep4 before) := by
  obtain ⟨actualPrefix,full,runtime,heapRep,finalCode,finalIp,finalSp,finalNat,returnWord⟩ :=
    FirmwareAdmittedApplicationPrepPrefixDraft.admitted_eval_application_four_prefix
      (Protected := Protected) (ceiling := ceiling) world rep code entry cs ss lower upper bounded
  obtain ⟨remaining,cost,last⟩ :=
    FirmwareAdmittedFullCpuHeadDraft.admitted_full_prefix_suffix full actualPrefix run
  exact ⟨remaining,cost,actualPrefix,last,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,
    heapRep,finalCode,finalIp,finalSp,finalNat,returnWord,full,runtime⟩

end SectorLisp.X86.FirmwareAdmittedApplicationPrepObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationPrepObservedDraft.admitted_eval_application_four_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedApplicationFourteenDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvalCellHeaderDraft FirmwareAdmittedEvalNonQuoteDraft
open FirmwareAdmittedApplicationPrepPrefixDraft FirmwareAdmittedApplicationTypedEntryDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies the actual Generic7,
NonQuote3, application4 and pure typed-entry providers with real imports.
The public original statement is unchanged; no child-return premise is added. -/

private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

private theorem actual_application_dispatch_ten
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {before : State} {address ceiling : Nat}
    {function arguments : Ptr} {world : BiosWorld} (auxiliary : Bool)
    (initial : Compatible before world) (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (expressionWord : before.regs .ax=encodePtr (.cell address))
    (forward : before.flags.direction=false) (code : RuntimeCodeLoaded before)
    (entry : before.ip=409) (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      10 before (evalCondRun auxiliary before) world world [] ∧
    Compatible (evalCondRun auxiliary before) world ∧
    RuntimeCore.Steps 10 before (evalCondRun auxiliary before) ∧
    EvalApplicationEntryPost semantic before (evalCondRun auxiliary before) function arguments := by
  obtain ⟨headPrefix,headRuntime,header,headSp⟩ :=
    admitted_eval_cell_header_seven_prefix world auxiliary rep cell expressionWord forward code entry bounded
  have high := eval_cell_word_high rep.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps code entry high auxiliary
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceWord : (evalCellDispatch auxiliary before).regs .ax=encodePtr (.cell address) :=
    (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have words := assembly_fetch_words sourceRep cell
  have notQuoteWord : encodePtr function≠BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective rep.heap.capacity header.functionBound
      (show PtrInHeap semantic.data.next (.atom 12) from by change 12<32768; decide)
    simpa only [encodePtr] using equal
  have quoteFlag : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12)==0)=false
    rw [sourceWord,words.2.1]
    exact eval_subtract_beq_zero_false notQuoteWord
  obtain ⟨branchPrefix,branchCode,branchSp⟩ := admitted_eval_nonquote_three_prefix world
    header.code header.entry quoteFlag (by simpa only [headSp] using bounded)
  have allPrefix : AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      10 before (evalCondRun auxiliary before) world world [] := by
    simpa only [evalCondRun,List.nil_append] using AdmittedBiosPrefix.append_prefix headPrefix branchPrefix
  have allRuntime : RuntimeCore.Steps 10 before (evalCondRun auxiliary before) :=
    runtime_append headRuntime (eval_nonquote_branch_runtime header.code header.entry quoteFlag)
  have post := (eval_application_dispatch_execution rep cell notQuote notCond expressionWord
    forward code entry auxiliary).2.1
  exact ⟨allPrefix,AdmittedBiosPrefix.compatible transport allPrefix initial,allRuntime,post⟩

/-- The original represented general-application input produces fourteen
actual CPU edges, an admitted guarded actualPrefix and the full typed Evlis entry.
Every TEST auxiliary choice is accepted; no child completion is a premise.
This is an existence actualPrefix, not universal observed-return refinement. -/
theorem admitted_application_fourteen_cpu_typed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input current : AssemblyConcrete.RuntimeEvalState}
    {before : State} {limit address evlisReserve applyReserve : Nat}
    {function arguments environment result : Ptr} (auxiliary : Bool)
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) input.eval.world input.eval.world [] ∧
    Compatible (evalApplicationPrep4 (evalCondRun auxiliary before)) input.eval.world ∧
    EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments ∧
    EvalApplicationEvlisPre input.eval (evalCondRun auxiliary before)
      (evalApplicationPrep4 (evalCondRun auxiliary before)) function arguments environment ∧
    RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun auxiliary before))
      limit evlisReserve arguments environment ∧
    RuntimeCore.Steps 14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) ∧
    ArchitectureCore.Steps 14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) ∧
    BiosExecution 14 before (evalApplicationPrep4 (evalCondRun auxiliary before))
      input.eval.world input.eval.world [] ∧
    ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-8 := by
  obtain ⟨dispatchPrefix,dispatchCompatible,dispatchRuntime,dispatchPost⟩ :=
    actual_application_dispatch_ten transport auxiliary initial
      parent.representation.runtime.evaluation cell notQuote notCond parent.expressionWord
      parent.direction parent.code parent.entry (Nat.le_refl _)
  obtain ⟨setup,childEntry⟩ := runtime_application_evlis_entry_of_actual_dispatch parent dispatchPost
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨prepPrefix,full,runtime,heap,codeOut,ip,rawStack,stack,returnWord⟩ :=
    admitted_eval_application_four_prefix (ceiling := (before.regs .sp).toNat)
      input.eval.world dispatchParent.representation.runtime.evaluation.heap
      dispatchParent.code dispatchPost.entry dispatchParent.cs dispatchParent.ss
      floor.1 dispatchParent.room.upper
      (by simpa only [dispatchSp] using Nat.le_refl (before.regs .sp).toNat)
  have compatible := AdmittedBiosPrefix.compatible transport prepPrefix dispatchCompatible
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix dispatchPrefix prepPrefix
  have allRuntime : RuntimeCore.Steps 14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) :=
    runtime_append dispatchRuntime runtime
  have allStack : ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat=
      (before.regs .sp).toNat-8 := by
    simpa only [dispatchSp] using stack
  exact ⟨allPrefix,compatible,dispatchPost,setup,childEntry,allRuntime,
    ArchitectureCore.base_steps_lift allRuntime,bios_execution_base_steps allRuntime input.eval.world,allStack⟩

end SectorLisp.X86.FirmwareAdmittedApplicationFourteenDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationFourteenDraft.admitted_application_fourteen_cpu_typed_entry


namespace SectorLisp.X86.FirmwareAdmittedApplicationEvlisExistenceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationFourteenDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host supplies current genuine14/125,
   original typed-entry resources and public child-prefix26/actualPrefix-append29.
   Original complete statement and child-IH derivation retained.
 The original uniform admitted Evlis IH supplies
   its own actual first return. Count/state/world/events/post are outputs of
   that IH, never an expected child endpoint or completed execution premise. -/

/-- The actual fourteen CPU edges and a uniform admitted Evlis first-return
IH construct a nonstopping parent actualPrefix through the child's real return435.
The original Evlis admission, full runtime spare, saved caller values and
compatibility survive. This is not yet the parent's full first return. -/
theorem admitted_application_evlis_first_return_parent_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit address evlisReserve applyReserve : Nat}
    {function arguments environment values result : Ptr} {firstEvents : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input)
    (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisIH : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents) :
    ∃ (childCount : Nat) (returned : State),
      AdmittedBiosPrefix Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        (14+childCount) before returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected
        (fun state => ((evalApplicationPrep4 (evalCondRun false before)).regs .sp).toNat<
          (state.regs .sp).toNat)
        childCount (evalApplicationPrep4 (evalCondRun false before)) returned
        input.eval.world middle.eval.world firstEvents ∧
      EvalApplicationEvlisReturnPost input.eval middle.eval (evalCondRun false before)
        returned function values environment ∧
      RuntimeSpareRep middle returned limit ∧ Compatible returned middle.eval.world ∧
      EvalApplicationEntryPost input.eval before (evalCondRun false before) function arguments ∧
      EvalApplicationEvlisPre input.eval (evalCondRun false before)
        (evalApplicationPrep4 (evalCondRun false before)) function arguments environment ∧
      RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun false before))
        limit evlisReserve arguments environment := by
  obtain ⟨prefix14,compatibleEntry,dispatchPost,setup,childEntry,runtime14,cpu14,bios14,calledNat⟩ :=
    FirmwareAdmittedApplicationFourteenDraft.admitted_application_fourteen_cpu_typed_entry
      transport false parent initial cell notQuote notCond
  obtain ⟨childCount,returned,next,actualEvents,first,callee,represented,eventSound,worldSound,
    actualCpu,actualBios,compatibleReturn⟩ :=
    evlisIH (evalApplicationPrep4 (evalCondRun false before)) childEntry invariant compatibleEntry
  rw [eventSound,worldSound] at first
  rw [worldSound] at compatibleReturn
  have included : ∀ state : State,
      (before.regs .sp).toNat<(state.regs .sp).toNat →
      ((evalApplicationPrep4 (evalCondRun false before)).regs .sp).toNat<
        (state.regs .sp).toNat := by
    intro state crossed
    rw [calledNat]
    omega
  have childPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      childCount (evalApplicationPrep4 (evalCondRun false before)) returned
      input.eval.world middle.eval.world firstEvents :=
    admitted_child_until_parent_prefix included first
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+childCount) before returned input.eval.world middle.eval.world firstEvents := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix prefix14 childPrefix
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have returnedPost := eval_application_evlis_return_bridge setup callee dispatchParent.environmentWord
    dispatchPost.entry dispatchParent.ss floor.1 dispatchParent.room.upper
  exact ⟨childCount,returned,allPrefix,first,returnedPost,represented,compatibleReturn,
    dispatchPost,setup,childEntry⟩

end SectorLisp.X86.FirmwareAdmittedApplicationEvlisExistenceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationEvlisExistenceDraft.admitted_application_evlis_first_return_parent_prefix


namespace SectorLisp.X86.FirmwareAdmittedApplicationObservedEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationDispatchDraft FirmwareAdmittedApplicationTypedEntryDraft
open FirmwareAdmittedApplicationPrepObservedDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host provides the current thin
Observed10, actual application4 observed suffix and original pure typed-entry.
Original parent, observed SAME run, resources and ten-result tuple unchanged. -/

theorem admitted_application_observed_fourteen_typed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input current : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit address evlisReserve applyReserve count : Nat}
    {function arguments environment result : Ptr} {after : BiosWorld} {actualEvents : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (run : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=14+remaining ∧
      AdmittedBiosUntil Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        remaining (evalApplicationPrep4 (evalCondRun auxiliary before)) actual
        input.eval.world after actualEvents ∧
      AdmittedBiosPrefix Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        14 before (evalApplicationPrep4 (evalCondRun auxiliary before))
        input.eval.world input.eval.world [] ∧
      Compatible (evalApplicationPrep4 (evalCondRun auxiliary before)) input.eval.world ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments ∧
      EvalApplicationEvlisPre input.eval (evalCondRun auxiliary before)
        (evalApplicationPrep4 (evalCondRun auxiliary before)) function arguments environment ∧
      RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun auxiliary before))
        limit evlisReserve arguments environment ∧
      ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-8 := by
  obtain ⟨auxiliary,prepCount,dispatchCost,dispatchPrefix,dispatchTail,dispatchCompatible,
    dispatchRuntime,dispatchPost⟩ := admitted_application_dispatch10_observed_suffix transport
      initial parent.representation.runtime.evaluation cell notQuote notCond parent.expressionWord
      parent.direction parent.code parent.entry (Nat.le_refl _) run
  obtain ⟨setup,childEntry⟩ := runtime_application_evlis_entry_of_actual_dispatch parent dispatchPost
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨remaining,prepCost,prepPrefix,suffix,compatible,heap,codeOut,ip,rawStack,stack,returnWord,full,runtime⟩ :=
    admitted_eval_application_four_observed_suffix (ceiling := (before.regs .sp).toNat)
      transport dispatchCompatible dispatchParent.representation.runtime.evaluation.heap
      dispatchParent.code dispatchPost.entry dispatchParent.cs dispatchParent.ss
      floor.1 dispatchParent.room.upper (by simpa only [dispatchSp] using Nat.le_refl (before.regs .sp).toNat)
      dispatchTail
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      14 before (evalApplicationPrep4 (evalCondRun auxiliary before)) input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix dispatchPrefix prepPrefix
  have allStack : ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat=
      (before.regs .sp).toNat-8 := by
    simpa only [dispatchSp] using stack
  exact ⟨auxiliary,remaining,by omega,suffix,allPrefix,compatible,dispatchPost,setup,childEntry,allStack⟩

end SectorLisp.X86.FirmwareAdmittedApplicationObservedEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationObservedEntryDraft.admitted_application_observed_fourteen_typed_entry


namespace SectorLisp.X86.FirmwareAdmittedApplicationObservedEvlisReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationObservedEntryDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies current original
Observed14/68 and its actual Observed10/82, Observed4/42, typed-entry providers.
The original Evlis observed IH is retained, not discharged. No raw inverse. -/

/-- The original admitted observation supplies its own child first return.
Its actual actualPrefix and remaining parent suffix are preserved, while the
original contextual observed Evlis IH proves the full child post and world.
No unrestricted raw child IH or chosen child completion is a premise. -/
theorem admitted_application_observed_evlis_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input middle current : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit address evlisReserve applyReserve count : Nat}
    {function arguments environment values result : Ptr}
    {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (run : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ (auxiliary : Bool) (childCount remaining : Nat) (returned : State) (tailEvents : List BiosEvent),
      count=14+childCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      AdmittedBiosPrefix Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        (14+childCount) before returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected
        (fun state => ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
          (state.regs .sp).toNat)
        childCount (evalApplicationPrep4 (evalCondRun auxiliary before)) returned
        input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvalApplicationEvlisReturnPost input.eval middle.eval (evalCondRun auxiliary before)
        returned function values environment ∧ RuntimeSpareRep middle returned limit ∧
      Compatible returned middle.eval.world ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments ∧
      EvalApplicationEvlisPre input.eval (evalCondRun auxiliary before)
        (evalApplicationPrep4 (evalCondRun auxiliary before)) function arguments environment ∧
      RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun auxiliary before))
        limit evlisReserve arguments environment := by
  obtain ⟨auxiliary,suffixCount,prefixCost,suffix,prefix14,compatibleEntry,
    dispatchPost,setup,childEntry,calledNat⟩ :=
    FirmwareAdmittedApplicationObservedEntryDraft.admitted_application_observed_fourteen_typed_entry
      transport parent initial cell notQuote notCond run
  have endpoint : ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
      (actual.regs .sp).toNat := by
    have crossed := bios_until_stopped (admitted_until_erases run)
    rw [calledNat]
    omega
  obtain ⟨childCount,remaining,returned,next,childEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    admitted_until_first_cut
      (childHalt := fun state => ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
        (state.regs .sp).toNat) suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,cpu,bios,compatible⟩ :=
    evlisIH (evalApplicationPrep4 (evalCondRun auxiliary before)) childEntry invariant compatibleEntry
      childCount returned next childEvents first
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last compatible
  rw [eventSound] at eventOrder
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+childCount) before returned input.eval.world middle.eval.world firstEvents := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix prefix14 guarded
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have returnedPost := eval_application_evlis_return_bridge setup callee dispatchParent.environmentWord
    dispatchPost.entry dispatchParent.ss floor.1 dispatchParent.room.upper
  exact ⟨auxiliary,childCount,remaining,returned,tailEvents,by omega,eventOrder,allPrefix,first,last,
    returnedPost,represented,compatible,dispatchPost,setup,childEntry⟩

end SectorLisp.X86.FirmwareAdmittedApplicationObservedEvlisReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationObservedEvlisReturnDraft.admitted_application_observed_evlis_return


namespace SectorLisp.X86.FirmwareAdmittedApplicationTwoChildExistenceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationEvlisExistenceDraft FirmwareAdmittedApplyPrepDraft
open FirmwareAdmittedApplicationTypedApplyDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host supplies current EvlisFirstReturn
   stage, pure typedApply94 and actual Apply3 prefix122. Only GC entry is built.
 Both uniform contextual FirstReturn IHs provide
   their own actual counts, endpoints, posts, worlds/events and compatibility.
   The composed parent actualPrefix stops at GC entry and does not execute GC. -/

/-- Original application resources and genuine uniform admitted child first
returns construct the actual GC440 pre, current invariant/spare/compatibility,
and one admitted parent actualPrefix through both returns. No machine child endpoint,
copy success, GC frame or final parent result is an input assumption. -/
theorem admitted_application_two_child_first_returns_gc_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit address evlisReserve applyReserve : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (evlisIH : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents) :
    ∃ (evlisCount applyCount : Nat) (gcEntry : State),
      AdmittedBiosPrefix Protected
        (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        (14+evlisCount+3+applyCount) before gcEntry
        input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      EvalApplicationGcPre input.eval current.eval (evalCondRun false before) gcEntry result environment ∧
      RuntimeSpareRep current gcEntry limit ∧ RuntimeRecursiveInvariant current ∧
      Compatible gcEntry current.eval.world ∧
      EvalApplicationEntryPost input.eval before (evalCondRun false before) function arguments := by
  obtain ⟨evlisCount,returned,evlisPrefix,evlisFirst,returnedPost,returnedRep,returnedCompatible,
    dispatchPost,evlisSetup,evlisEntry⟩ :=
    FirmwareAdmittedApplicationEvlisExistenceDraft.admitted_application_evlis_first_return_parent_prefix
      transport parent invariant initial
      cell notQuote notCond evlisIH
  have middleInvariant := runtime_evlis_recursive_invariant evlisEntry invariant evlisRun
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨applySetup,applyEntry,returnedNat,lower,upper,bounded⟩ :=
    runtime_application_apply_entry_of_actual_evlis_return dispatchParent evlisRun returnedPost returnedRep
  have returnedCs := (congrFun returnedPost.segments .cs).trans dispatchParent.cs
  have returnedSs := (congrFun returnedPost.segments .ss).trans dispatchParent.ss
  have originalBound : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    simpa only [dispatchSp] using bounded
  obtain ⟨applyPrefix,full,runtime,heap,codeOut,ip,stack,returnWord⟩ :=
    FirmwareAdmittedApplyPrepDraft.admitted_apply_prep_three_prefix
      (ceiling := (before.regs .sp).toNat) middle.eval.world
      returnedRep.runtime.evaluation.heap returnedPost.code returnedPost.entry
      returnedCs returnedSs lower upper originalBound
  have applyCompatible := AdmittedBiosPrefix.compatible transport applyPrefix returnedCompatible
  have calledNat : ((evalApplyPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [stack,returnedNat,dispatchSp]
  obtain ⟨applyCount,gcEntry,next,actualEvents,applyFirst,callee,represented,eventSound,worldSound,
    actualCpu,actualBios,compatible⟩ :=
    applyIH (evalApplyPrep3 returned) applyEntry middleInvariant applyCompatible
  rw [eventSound,worldSound] at applyFirst
  rw [worldSound] at compatible
  have included : ∀ state : State, (before.regs .sp).toNat<(state.regs .sp).toNat →
      ((evalApplyPrep3 returned).regs .sp).toNat<(state.regs .sp).toNat := by
    intro state crossed
    rw [calledNat]
    omega
  have applyGuarded : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      applyCount (evalApplyPrep3 returned) gcEntry middle.eval.world current.eval.world secondEvents :=
    admitted_child_until_parent_prefix included applyFirst
  have callPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+evlisCount+3) before (evalApplyPrep3 returned)
      input.eval.world middle.eval.world firstEvents := by
    simpa only [List.append_nil] using AdmittedBiosPrefix.append_prefix evlisPrefix applyPrefix
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+evlisCount+3+applyCount) before gcEntry
      input.eval.world current.eval.world (firstEvents++secondEvents) :=
    AdmittedBiosPrefix.append_prefix callPrefix applyGuarded
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have gcPre := eval_application_apply_return_bridge returnedPost applySetup callee
    dispatchParent.environmentWord dispatchParent.environmentBound dispatchParent.ss floor.1 dispatchParent.room.upper
  have currentInvariant := runtime_apply_recursive_invariant applyEntry middleInvariant applyRun
  exact ⟨evlisCount,applyCount,gcEntry,allPrefix,gcPre,represented,currentInvariant,compatible,dispatchPost⟩

end SectorLisp.X86.FirmwareAdmittedApplicationTwoChildExistenceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationTwoChildExistenceDraft.admitted_application_two_child_first_returns_gc_entry


namespace SectorLisp.X86.FirmwareAdmittedRuntimeApplicationFirstReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationTwoChildExistenceDraft FirmwareAdmittedEvalGcProcedureDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original full FirstReturn application
goal and both uniform child IHs unchanged. Actual child stages derive GCpre;
the common original resource lemma supplies all GC conditions. Only the
already-established GC leaf is erased forward to calibrate full spare/profile. -/

theorem admitted_runtime_eval_application_first_return_goal_of_callees
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  intro before parent invariant initial
  obtain ⟨evlisCount,applyCount,gcEntry,actualPrefix,gcPre,gcRep,currentInvariant,gcCompatible,dispatchPost⟩ :=
    FirmwareAdmittedApplicationTwoChildExistenceDraft.admitted_application_two_child_first_returns_gc_entry
      transport parent invariant initial
      cell notQuote notCond evlisRun applyRun evlisIH applyIH
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨v,value,actualLower,actualUpper,actualCapacity,fields,nameFloor,
    actualSpare,originalLower,gcStack⟩ :=
    FirmwareAdmittedApplicationGcResourceDraft.runtime_application_actual_gc_resources
      dispatchParent evlisRun applyRun gcPre gcRep currentInvariant fits capacity
  obtain ⟨gcFirstGoal,gcObservedGoal⟩ :=
    FirmwareAdmittedRuntimeGcPairCurrentDraft.admitted_runtime_gc_car_first_original_goal_pair
      transport profile gcPre gcRep currentInvariant.valid value dispatchParent.cs dispatchParent.ss
      dispatchParent.es dispatchParent.bx dispatchParent.direction originalLower actualLower actualUpper
      actualCapacity fields actualSpare gcCompatible
  obtain ⟨gcCount,out,gcFirst,profilePost,represented,tree,gcCost,gcCpu,gcBios,gcFinalCompatible⟩ := gcFirstGoal
  have originalPost := eval_application_entry_post_compose dispatchPost profilePost parent.room.upper
  have gcOriginal : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      gcCount gcEntry out current.eval.world current.eval.world [] := by
    simpa only [dispatchSp] using gcFirst
  have whole : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      ((14+evlisCount+3+applyCount)+gcCount) before out
      input.eval.world current.eval.world (firstEvents++secondEvents) := by
    simpa only [List.append_nil] using AdmittedBiosPrefix.append_until actualPrefix gcOriginal
  have models := admitted_until_actual_models whole
  exact ⟨(14+evlisCount+3+applyCount)+gcCount,out,current.eval.world,firstEvents++secondEvents,
    whole,originalPost,represented,rfl,rfl,models.2,models.1,gcFinalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeApplicationFirstReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeApplicationFirstReturnDraft.admitted_runtime_eval_application_first_return_goal_of_callees


namespace SectorLisp.X86.FirmwareAdmittedApplicationObservedApplyReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationObservedEvlisReturnDraft FirmwareAdmittedApplicationApplyStageDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies current Evlis-return86
and typed Apply-stage55 with their real parent providers. Original uniform
child IHs and finite semantics remain premises; this ends at GC440 pre,
not GC completion or the full application goal. -/

/-- Both actual child returns come from the SAME admitted parent observation.
Original contextual child IHs prove their complete posts, compatibility and
worlds; pure child semantics transport runtime invariants. Actual event order,
the guarded parent actualPrefix and GC440 suffix are preserved. -/
theorem admitted_application_observed_apply_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit address evlisReserve applyReserve count : Nat}
    {function arguments environment values result : Ptr}
    {firstEvents secondEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents)
    (observed : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ (auxiliary : Bool) (evlisCount applyCount remaining : Nat) (gcEntry : State) (gcEvents : List BiosEvent),
      count=14+evlisCount+3+applyCount+remaining ∧ actualEvents=firstEvents++secondEvents++gcEvents ∧
      AdmittedBiosPrefix Protected (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        (14+evlisCount+3+applyCount) before gcEntry input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      AdmittedBiosUntil Protected (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        remaining gcEntry actual current.eval.world after gcEvents ∧
      EvalApplicationGcPre input.eval current.eval (evalCondRun auxiliary before) gcEntry result environment ∧
      RuntimeSpareRep current gcEntry limit ∧ RuntimeRecursiveInvariant current ∧
      Compatible gcEntry current.eval.world ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments := by
  obtain ⟨auxiliary,evlisCount,continuationCount,returned,continuationEvents,firstCost,firstEventOrder,
    evlisPrefix,evlisFirst,continuation,returnedPost,returnedRep,returnedCompatible,
    dispatchPost,evlisSetup,evlisEntry⟩ :=
    FirmwareAdmittedApplicationObservedEvlisReturnDraft.admitted_application_observed_evlis_return
      transport parent invariant initial cell notQuote notCond evlisIH observed
  have middleInvariant := runtime_evlis_recursive_invariant evlisEntry invariant evlisRun
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  have continuationDispatch : AdmittedBiosUntil Protected
      (fun state => ((evalCondRun auxiliary before).regs .sp).toNat<(state.regs .sp).toNat)
      continuationCount returned actual middle.eval.world after continuationEvents := by
    simpa only [dispatchSp] using continuation
  obtain ⟨applySuffixCount,applyPrefixCost,applyPrefix,applySetup,applyEntry,applyCompatible,applySuffix,stack⟩ :=
    FirmwareAdmittedApplicationApplyStageDraft.admitted_application_apply_stage_of_actual_evlis_return
      transport dispatchParent evlisRun
      returnedPost returnedRep returnedCompatible continuationDispatch
  have applySuffixOriginal : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      applySuffixCount (evalApplyPrep3 returned) actual middle.eval.world after continuationEvents := by
    simpa only [dispatchSp] using applySuffix
  have applyPrefixOriginal : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      3 returned (evalApplyPrep3 returned) middle.eval.world middle.eval.world [] := by
    simpa only [dispatchSp] using applyPrefix
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have firstNat : ((evalCondRun auxiliary before).regs .sp-2).toNat=
      ((evalCondRun auxiliary before).regs .sp).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : ((evalCondRun auxiliary before).regs .sp-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2) 2
      (by rw [firstNat]; have lower := floor.1; omega)
  have thirdNat : ((evalCondRun auxiliary before).regs .sp-2-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2-2) 2
      (by rw [secondNat,firstNat]; have lower := floor.1; omega)
  have calledNat : ((evalApplyPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [applySetup.stack,returnedPost.stack,thirdNat,secondNat,firstNat,dispatchSp]
    omega
  have endpoint : ((evalApplyPrep3 returned).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped (admitted_until_erases observed)
    rw [calledNat]
    omega
  obtain ⟨applyCount,remaining,gcEntry,next,prefixEvents,gcEvents,secondCost,secondEventOrder,
    applyFirst,applyGuarded,gcTail⟩ := admitted_until_first_cut
      (childHalt := fun state => ((evalApplyPrep3 returned).regs .sp).toNat<(state.regs .sp).toNat)
      applySuffixOriginal endpoint
  obtain ⟨callee,represented,eventSound,worldSound,cpu,bios,compatible⟩ :=
    applyIH (evalApplyPrep3 returned) applyEntry middleInvariant applyCompatible
      applyCount gcEntry next prefixEvents applyFirst
  have gcPre := eval_application_apply_return_bridge returnedPost applySetup callee
    dispatchParent.environmentWord dispatchParent.environmentBound dispatchParent.ss floor.1 dispatchParent.room.upper
  have currentInvariant := runtime_apply_recursive_invariant applyEntry middleInvariant applyRun
  rw [eventSound,worldSound] at applyGuarded
  rw [worldSound] at gcTail compatible
  rw [eventSound] at secondEventOrder
  rw [secondEventOrder] at firstEventOrder
  have eventOrder : actualEvents=firstEvents++secondEvents++gcEvents := by
    simpa only [List.append_assoc] using firstEventOrder
  have callPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+evlisCount+3) before (evalApplyPrep3 returned) input.eval.world middle.eval.world firstEvents := by
    simpa only [List.append_nil] using AdmittedBiosPrefix.append_prefix evlisPrefix applyPrefixOriginal
  have allPrefix : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (14+evlisCount+3+applyCount) before gcEntry input.eval.world current.eval.world (firstEvents++secondEvents) :=
    AdmittedBiosPrefix.append_prefix callPrefix applyGuarded
  exact ⟨auxiliary,evlisCount,applyCount,remaining,gcEntry,gcEvents,by omega,eventOrder,
    allPrefix,gcTail,gcPre,represented,currentInvariant,compatible,dispatchPost⟩

end SectorLisp.X86.FirmwareAdmittedApplicationObservedApplyReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationObservedApplyReturnDraft.admitted_application_observed_apply_return


namespace SectorLisp.X86.FirmwareAdmittedRuntimeApplicationObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedApplicationObservedApplyReturnDraft FirmwareAdmittedEvalGcProcedureDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original full Observed application
goal and both uniform child IHs unchanged. Actual child stages derive GCpre;
the common original resource lemma supplies all GC conditions. Only the
already-established GC leaf is erased forward to calibrate full spare/profile. -/

theorem admitted_runtime_eval_application_observed_goal_of_callees
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨auxiliary,evlisCount,applyCount,gcCount,gcEntry,gcEvents,cost,eventOrder,actualPrefix,gcTail,
    gcPre,gcRep,currentInvariant,gcCompatible,dispatchPost⟩ :=
    FirmwareAdmittedApplicationObservedApplyReturnDraft.admitted_application_observed_apply_return
      transport parent invariant initial cell notQuote notCond
      evlisRun applyRun evlisIH applyIH observed
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨v,value,actualLower,actualUpper,actualCapacity,fields,nameFloor,
    actualSpare,originalLower,gcStack⟩ :=
    FirmwareAdmittedApplicationGcResourceDraft.runtime_application_actual_gc_resources
      dispatchParent evlisRun applyRun gcPre gcRep currentInvariant fits capacity
  obtain ⟨gcFirstGoal,gcObservedGoal⟩ :=
    FirmwareAdmittedRuntimeGcPairCurrentDraft.admitted_runtime_gc_car_first_original_goal_pair
      transport profile gcPre gcRep currentInvariant.valid value dispatchParent.cs dispatchParent.ss
      dispatchParent.es dispatchParent.bx dispatchParent.direction originalLower actualLower actualUpper
      actualCapacity fields actualSpare gcCompatible
  have gcObserved : AdmittedBiosUntil Protected
      (fun machine => ((evalCondRun auxiliary before).regs .sp).toNat<(machine.regs .sp).toNat)
      gcCount gcEntry actual current.eval.world after gcEvents := by
    simpa only [dispatchSp] using gcTail
  obtain ⟨post,represented,gcCost,worldSame,eventsSame,gcCpu,gcBios,gcFinalCompatible⟩ :=
    gcObservedGoal gcCount actual after gcEvents gcObserved
  have originalPost := eval_application_entry_post_compose dispatchPost post parent.room.upper
  rw [eventsSame,List.append_nil] at eventOrder
  have models := admitted_until_actual_models observed
  exact ⟨originalPost,represented,eventOrder,worldSame,models.2,models.1,gcFinalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeApplicationObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeApplicationObservedDraft.admitted_runtime_eval_application_observed_goal_of_callees


namespace SectorLisp.X86.FirmwareAdmittedRuntimeApplicationGoalPairDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Original application goal pair,
original full profile, resource conditions and two original uniform child
pairs retained. Current71/64 providers supply the original FQ conclusions. -/

theorem admitted_runtime_eval_application_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  exact ⟨FirmwareAdmittedRuntimeApplicationFirstReturnDraft.admitted_runtime_eval_application_first_return_goal_of_callees transport cell notQuote notCond
      evlisRun applyRun profile fits capacity evlisIH.1 applyIH.1,
    FirmwareAdmittedRuntimeApplicationObservedDraft.admitted_runtime_eval_application_observed_goal_of_callees transport cell notQuote notCond
      evlisRun applyRun profile fits capacity evlisIH.2 applyIH.2⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeApplicationGoalPairDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeApplicationGoalPairDraft.admitted_runtime_eval_application_original_goal_pair


namespace SectorLisp.X86.FirmwareAdmittedApplicationResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original resource.application
constructor. Finite child semantics only erase forward from its original
budgets; both uniform contextual child pairs remain mutual recursor obligations.
Original CarFirst profile, GcStackFits and forall-tree capacity are retained. -/

theorem compatible_runtime_eval_resource_application_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisBudget : RuntimeEvlisResourceBudget policy limit input arguments environment middle values firstEvents evlisReserve)
    (applyBudget : RuntimeApplyResourceBudget policy limit middle function values environment current result secondEvents applyReserve)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected middle current limit applyReserve function values environment result secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  exact FirmwareAdmittedRuntimeApplicationGoalPairDraft.admitted_runtime_eval_application_original_goal_pair
    transport cell notQuote notCond (runtime_evlis_resource_budget_semantics evlisBudget)
    (runtime_apply_resource_budget_semantics applyBudget) profile fits capacity evlisIH applyIH

end SectorLisp.X86.FirmwareAdmittedApplicationResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplicationResourceDraft.compatible_runtime_eval_resource_application_original_goals
