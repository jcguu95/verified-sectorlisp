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
import SectorLisp.X86.AdmittedEvalCellPrefixKernelCheck
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedCpuGcLeafKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.RuntimeCondFirstReturnRefinement
import SectorLisp.X86.EvalCondBios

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

namespace SectorLisp.X86.FirmwareAdmittedCondHeaderResourceDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / UNCOMPILED. Original typed COND parent produces the
actual header representation, comparison flag, argument and whole spare
memory for every TEST auxiliary. No machine success or frame is assumed. -/
theorem runtime_cond_actual_header_resources
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit reserve address : Nat} {arguments environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeEvalEntry semantic before limit reserve (.cell address) environment)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,arguments))
    :
    EvalMemoryRep semantic.eval (evalCell4 (evalCellDispatch auxiliary before)) ∧
    RuntimeCodeLoaded (evalCell4 (evalCellDispatch auxiliary before)) ∧
    (evalCell4 (evalCellDispatch auxiliary before)).ip=422 ∧
    (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false ∧
    (evalCell4 (evalCellDispatch auxiliary before)).regs .di=encodePtr arguments ∧
    (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp ∧
    RuntimeSpareRep semantic (evalCell4 (evalCellDispatch auxiliary before)) limit := by
  have rep := parent.representation.runtime.evaluation
  have high := eval_cell_word_high rep.heap cell parent.expressionWord
  have dispatch := eval_cell_dispatch_steps parent.code parent.entry high auxiliary
  have frame := dispatch.2.2
  have sourceRep := eval_readonly_memory rep frame
  have sourceWord := (congrFun frame.registers .ax).trans parent.expressionWord
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using parent.code index inside
  have header := eval_cell_header_execution sourceRep cell sourceWord
    (frame.direction.trans parent.direction) sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)=BitVec.ofNat 16 18 := by
    rw [sourceWord]
    exact words.2.1
  have zero : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12) == 0)=false
    rw [operatorWord]
    decide
  have stack : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (header.2.1.frame.registers .sp (by decide) (by decide) (by decide)).trans
      (congrFun frame.registers .sp)
  have memory := header.2.1.frame.memory.trans frame.memory
  have segments := header.2.1.frame.segments.trans frame.segments
  have spare := runtime_spare_readonly_rep parent.representation header.2.1.representation memory segments
  exact ⟨header.2.1.representation,header.2.1.code,header.2.1.entry,zero,
    header.2.1.argumentWord,stack,spare⟩

end SectorLisp.X86.FirmwareAdmittedCondHeaderResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondHeaderResourceDraft.runtime_cond_actual_header_resources


namespace SectorLisp.X86.FirmwareAdmittedCondEvconResourceDraft

/- SOURCE_ONLY / UNCOMPILED. Actual decoded COND post gives the original
Evcon390 tail entry and unchanged stack. Only the parent's conservative
max16 room is weakened to the original recursive reserve, without adding
any child execution, output, frame or capacity premise. -/
theorem runtime_cond_actual_evcon_entry_resources
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit childReserve address : Nat} {clauses environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeEvalEntry semantic before limit (max 16 childReserve) (.cell address) environment)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses)) :
    EvalCondEntryPost semantic.eval before (evalCondRun auxiliary before) clauses ∧
    RuntimeSpareRep semantic (evalCondRun auxiliary before) limit ∧
    RuntimeEvconEntry semantic (evalCondRun auxiliary before) limit childReserve clauses environment ∧
    (evalCondRun auxiliary before).regs .sp=before.regs .sp := by
  have dispatch := eval_cond_dispatch_execution parent.representation.runtime.evaluation
    cell parent.expressionWord parent.direction parent.code parent.entry auxiliary
  have post := dispatch.2.1
  have spare := runtime_spare_readonly_rep parent.representation post.representation
    post.frame.memory post.frame.segments
  have original := runtime_evcon_entry_of_cond parent post
  have room := runtime_stack_room_weaken original.room (Nat.le_max_right 16 childReserve)
  have common : RuntimeCallPre semantic (evalCondRun auxiliary before) limit childReserve environment :=
    { original.toRuntimeCallPre with room := room }
  have child : RuntimeEvconEntry semantic (evalCondRun auxiliary before) limit childReserve clauses environment :=
    ⟨common,original.entry,original.clausesWord,original.clausesBound⟩
  exact ⟨post,spare,child,(eval_cond_entry_tail_frame post).stack⟩

end SectorLisp.X86.FirmwareAdmittedCondEvconResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondEvconResourceDraft.runtime_cond_actual_evcon_entry_resources


namespace SectorLisp.X86.FirmwareAdmittedCondTailPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Actual JE422/CMP424/JE427 reads the original
encoded operator18. The final branch is derived, not supplied as a flag. -/
private theorem set_ip_frame (before : State) (target : Word) : EvalReadOnly before (setIp before target) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cond_first_readonly (before : State) : EvalReadOnly before (evalCond1 before) := by
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> exact set_ip_frame before _

theorem cond_first_ip {before : State} (entry : before.ip=422) (notQuote : before.flags.zero=false) :
    (evalCond1 before).ip=424 := by
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
  rw [entry]
  simp [setIp]

theorem cond_second_ip {before : State} (entry : before.ip=422) (notQuote : before.flags.zero=false) :
    (evalCond2 before).ip=427 := by
  simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
  rw [cond_first_ip entry notQuote]
  decide

theorem admitted_cond_three_prefix {Protected : Address → Prop} {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=422)
    (notQuote : before.flags.zero=false) (operatorWord : before.regs .ax=BitVec.ofNat 16 18)
    (bounded : (before.regs .sp).toNat≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      3 before (evalCond3 before) world world [] ∧
    RuntimeCore.Steps 3 before (evalCond3 before) ∧ RuntimeCodeLoaded (evalCond3 before) ∧
    (evalCond3 before).ip=390 ∧ (evalCond3 before).regs .sp=before.regs .sp ∧
    EvalReadOnly before (evalCond3 before) := by
  have frame1 := cond_first_readonly before
  have frame2 : EvalReadOnly (evalCond1 before) (evalCond2 before) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have frame3 : EvalReadOnly (evalCond2 before) (evalCond3 before) := by
    unfold evalCond3
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
    split <;> exact set_ip_frame (evalCond2 before) _
  have code1 : RuntimeCodeLoaded (evalCond1 before) := by
    intro i bound
    simpa only [frame1.memory,frame1.segments] using code i bound
  have code2 : RuntimeCodeLoaded (evalCond2 before) := by
    intro i bound
    simpa only [frame2.memory,frame2.segments] using code1 i bound
  have ip1 := cond_first_ip entry notQuote
  have ip2 := cond_second_ip entry notQuote
  have encoded0 : before.ip=BitVec.ofNat 16 (evalCellSiteOffset .quoteBranch) := entry.trans (by decide)
  have encoded1 : (evalCond1 before).ip=BitVec.ofNat 16 (evalCellSiteOffset .condCompare) := ip1.trans (by decide)
  have encoded2 : (evalCond2 before).ip=BitVec.ofNat 16 (evalCellSiteOffset .condBranch) := ip2.trans (by decide)
  have step0 : RuntimeCore.Step before (evalCond1 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond1] using eval_cell_site_step code .quoteBranch encoded0 false⟩
  have step1 : RuntimeCore.Step (evalCond1 before) (evalCond2 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond2] using eval_cell_site_step code1 .condCompare encoded1 false⟩
  have step2 : RuntimeCore.Step (evalCond2 before) (evalCond3 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond3] using eval_cell_site_step code2 .condBranch encoded2 false⟩
  have outside : ∀ {a b : State}, b.memory=a.memory → OutsideInterpreterWriteFrame a b := by
    intro a b memory point outsidePoint
    exact congrFun memory point
  have sp1 := congrFun frame1.registers .sp
  have sp2 : (evalCond2 before).regs .sp=before.regs .sp := (congrFun frame2.registers .sp).trans sp1
  have actualPrefix : AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      3 before (evalCond3 before) world world [] :=
    .cpu (by omega) step0 (outside frame1.memory)
      (.cpu (by rw [sp1]; omega) step1 (outside frame2.memory)
        (.cpu (by rw [sp2]; omega) step2 (outside frame3.memory) (.zero _ _)))
  have frame := eval_cond_tail_frame before
  have finalCode : RuntimeCodeLoaded (evalCond3 before) := by
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
  have finalIp := (eval_cond_tail_execution code entry notQuote operatorWord).2.1
  exact ⟨actualPrefix,.succ step0 (.succ step1 (.succ step2 (.zero _))),finalCode,finalIp,
    congrFun frame.registers .sp,frame⟩

end SectorLisp.X86.FirmwareAdmittedCondTailPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondTailPrefixDraft.admitted_cond_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedCondTailObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedCondTailPrefixDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies actual prefix84 and
SharedChoices81 fixed-site head. Every suffix is extracted from the same run. -/
theorem admitted_cond_three_observed_suffix {Protected : Address → Prop}
    {halt : State → Prop} {before actual : State} {ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=422)
    (notQuote : before.flags.zero=false) (operatorWord : before.regs .ax=BitVec.ofNat 16 18)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosPrefix Protected halt 3 before (evalCond3 before) world world [] ∧
      AdmittedBiosUntil Protected halt remaining (evalCond3 before) actual world after events ∧
      RuntimeCore.Steps 3 before (evalCond3 before) ∧ RuntimeCodeLoaded (evalCond3 before) ∧
      (evalCond3 before).ip=390 ∧ EvalReadOnly before (evalCond3 before) := by
  have frame1 := cond_first_readonly before
  have code1 : RuntimeCodeLoaded (evalCond1 before) := by
    intro i bound
    simpa only [frame1.memory,frame1.segments] using code i bound
  have frame2 : EvalReadOnly (evalCond1 before) (evalCond2 before) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have code2 : RuntimeCodeLoaded (evalCond2 before) := by
    intro i bound
    simpa only [frame2.memory,frame2.segments] using code1 i bound
  have sp1 := congrFun frame1.registers .sp
  have sp2 : (evalCond2 before).regs .sp=before.regs .sp := (congrFun frame2.registers .sp).trans sp1
  have active0 := excluded before bounded
  have active1 : ¬halt (evalCond1 before) := excluded _ (by simpa only [sp1] using bounded)
  have active2 : ¬halt (evalCond2 before) := excluded _ (by simpa only [sp2] using bounded)
  have encoded0 : before.ip=BitVec.ofNat 16 (evalCellSiteOffset .quoteBranch) := entry.trans (by decide)
  have encoded1 : (evalCond1 before).ip=BitVec.ofNat 16 (evalCellSiteOffset .condCompare) :=
    (cond_first_ip entry notQuote).trans (by decide)
  have encoded2 : (evalCond2 before).ip=BitVec.ofNat 16 (evalCellSiteOffset .condBranch) :=
    (cond_second_ip entry notQuote).trans (by decide)
  obtain ⟨count1,cost1,outside0,tail1⟩ := FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
    code .quoteBranch encoded0 active0 observed
  change AdmittedBiosUntil Protected halt count1 (evalCond1 before) actual world after events at tail1
  obtain ⟨count2,cost2,outside1,tail2⟩ := FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
    code1 .condCompare encoded1 active1 tail1
  change AdmittedBiosUntil Protected halt count2 (evalCond2 before) actual world after events at tail2
  obtain ⟨remaining,cost3,outside2,tail3⟩ := FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head
    code2 .condBranch encoded2 active2 tail2
  change AdmittedBiosUntil Protected halt remaining (evalCond3 before) actual world after events at tail3
  obtain ⟨genuinePrefix,runtime,finalCode,finalIp,stack,frame⟩ :=
    admitted_cond_three_prefix (Protected := Protected) code entry notQuote operatorWord bounded world
  have step0 : RuntimeCore.Step before (evalCond1 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond1] using eval_cell_site_step code .quoteBranch encoded0 false⟩
  have step1 : RuntimeCore.Step (evalCond1 before) (evalCond2 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond2] using eval_cell_site_step code1 .condCompare encoded1 false⟩
  have step2 : RuntimeCore.Step (evalCond2 before) (evalCond3 before) :=
    ⟨false,by simpa only [evalCellSiteLength,evalCond3] using eval_cell_site_step code2 .condBranch encoded2 false⟩
  have actualPrefix : AdmittedBiosPrefix Protected halt 3 before (evalCond3 before) world world [] :=
    .cpu active0 step0 outside0 (.cpu active1 step1 outside1 (.cpu active2 step2 outside2 (.zero _ _)))
  exact ⟨remaining,by omega,actualPrefix,tail3,runtime,finalCode,finalIp,frame⟩

end SectorLisp.X86.FirmwareAdmittedCondTailObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondTailObservedDraft.admitted_cond_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedCondGenuinePrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Seven actual header instructions
and the genuine conditional three-step tail reach the full original typed
Evcon390 entry. Original max16 reserve protects the unchanged SP tail call. -/
theorem admitted_runtime_cond_original_typed_child_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit childReserve address : Nat} {clauses environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeEvalEntry semantic before limit (max 16 childReserve) (.cell address) environment)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (initial : Compatible before semantic.eval.world) :
    AdmittedBiosPrefix Protected (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      10 before (evalCondRun auxiliary before) semantic.eval.world semantic.eval.world [] ∧
    EvalCondEntryPost semantic.eval before (evalCondRun auxiliary before) clauses ∧
    RuntimeSpareRep semantic (evalCondRun auxiliary before) limit ∧
    RuntimeEvconEntry semantic (evalCondRun auxiliary before) limit childReserve clauses environment ∧
    (evalCondRun auxiliary before).regs .sp=before.regs .sp ∧
    Compatible (evalCondRun auxiliary before) semantic.eval.world := by
  obtain ⟨headerPrefix,headerRuntime,headerPost,headerSp⟩ :=
    FirmwareAdmittedEvalCellHeaderDraft.admitted_eval_cell_header_seven_prefix
      semantic.eval.world auxiliary parent.representation.runtime.evaluation cell
      parent.expressionWord parent.direction parent.code parent.entry (Nat.le_refl _)
  obtain ⟨rep,code,entry,notQuote,clausesWord,stack,spare⟩ :=
    FirmwareAdmittedCondHeaderResourceDraft.runtime_cond_actual_header_resources auxiliary parent cell
  have bounded : ((evalCell4 (evalCellDispatch auxiliary before)).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [stack]
    exact Nat.le_refl _
  obtain ⟨tailPrefix,tailRuntime,tailCode,tailIp,tailSp,tailFrame⟩ :=
    FirmwareAdmittedCondTailPrefixDraft.admitted_cond_three_prefix
      code entry notQuote headerPost.functionWord bounded semantic.eval.world
  have whole : AdmittedBiosPrefix Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      10 before (evalCondRun auxiliary before) semantic.eval.world semantic.eval.world [] := by
    simpa only [evalCondRun,List.nil_append] using
      AdmittedBiosPrefix.append_prefix headerPrefix tailPrefix
  obtain ⟨post,wholeSpare,child,wholeStack⟩ :=
    FirmwareAdmittedCondEvconResourceDraft.runtime_cond_actual_evcon_entry_resources auxiliary parent cell
  exact ⟨whole,post,wholeSpare,child,wholeStack,AdmittedBiosPrefix.compatible transport whole initial⟩

end SectorLisp.X86.FirmwareAdmittedCondGenuinePrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondGenuinePrefixDraft.admitted_runtime_cond_original_typed_child_prefix


namespace SectorLisp.X86.FirmwareAdmittedRuntimeCondFirstReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Genuine COND10 is a tail call at
unchanged SP. Append the original uniform Evcon FirstReturn IH; all original
caller, representation, ordered events and world conditions are conclusions. -/
theorem admitted_runtime_eval_cond_first_return_goal_of_evcon
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evconExists : AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output
      limit childReserve clauses environment result events) :
    AdmittedRuntimeEvalFirstReturnGoal Compatible Protected input output limit (max 16 childReserve)
      (.cell address) environment result events := by
  intro before parent invariant initial
  obtain ⟨actualPrefix,post,spare,entry,stack,compatible⟩ :=
    FirmwareAdmittedCondGenuinePrefixDraft.admitted_runtime_cond_original_typed_child_prefix
      transport false parent cell initial
  obtain ⟨childCount,actual,after,actualEvents,first,childPost,rep,eventSound,worldSound,cpu,bios,finalCompatible⟩ :=
    evconExists (evalCondRun false before) entry invariant compatible
  have sameFirst : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      childCount (evalCondRun false before) actual input.eval.world after actualEvents := by
    simpa only [stack] using first
  have whole : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      (10+childCount) before actual input.eval.world after actualEvents := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_until actualPrefix sameFirst
  have originalPost := eval_tail_post_compose (eval_cond_entry_tail_frame post) childPost parent.room.upper
  have raw := admitted_until_erases whole
  exact ⟨10+childCount,actual,after,actualEvents,whole,originalPost,rep,eventSound,worldSound,
    bios_until_steps raw,bios_until_raw raw,finalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeCondFirstReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeCondFirstReturnDraft.admitted_runtime_eval_cond_first_return_goal_of_evcon


namespace SectorLisp.X86.FirmwareAdmittedCondObservedEntryDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Extract the TEST auxiliary from
this original SAME observation, retain its three-step conditional suffix,
and construct the typed Evcon entry with exactly that auxiliary. -/
theorem admitted_runtime_cond_ten_observed_typed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit childReserve address count : Nat} {clauses environment : Ptr}
    {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeEvalEntry semantic before limit (max 16 childReserve) (.cell address) environment)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (initial : Compatible before semantic.eval.world)
    (run : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      count before actual semantic.eval.world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=10+remaining ∧
      AdmittedBiosPrefix Protected (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        10 before (evalCondRun auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      AdmittedBiosUntil Protected (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
        remaining (evalCondRun auxiliary before) actual semantic.eval.world after events ∧
      EvalCondEntryPost semantic.eval before (evalCondRun auxiliary before) clauses ∧
      RuntimeSpareRep semantic (evalCondRun auxiliary before) limit ∧
      RuntimeEvconEntry semantic (evalCondRun auxiliary before) limit childReserve clauses environment ∧
      (evalCondRun auxiliary before).regs .sp=before.regs .sp ∧
      Compatible (evalCondRun auxiliary before) semantic.eval.world := by
  obtain ⟨auxiliary,headRemaining,headCost,headPrefix,headSuffix,headCompatible,headRuntime,header,headSp⟩ :=
    FirmwareAdmittedEvalCellObservedDraft.admitted_eval_cell_header7_observed_suffix
      transport initial parent.representation.runtime.evaluation cell parent.expressionWord
      parent.direction parent.code parent.entry (Nat.le_refl _) run
  obtain ⟨representation,code,entry,notQuote,clausesWord,stack,spare⟩ :=
    FirmwareAdmittedCondHeaderResourceDraft.runtime_cond_actual_header_resources auxiliary parent cell
  have bounded : ((evalCell4 (evalCellDispatch auxiliary before)).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [headSp]
    exact Nat.le_refl _
  obtain ⟨remaining,tailCost,tailPrefix,tailSuffix,tailRuntime,tailCode,tailIp,tailFrame⟩ :=
    FirmwareAdmittedCondTailObservedDraft.admitted_cond_three_observed_suffix
      code entry notQuote header.functionWord bounded (fun state bound => Nat.not_lt_of_ge bound) headSuffix
  obtain ⟨actualPrefix,post,wholeSpare,child,wholeStack,compatible⟩ :=
    FirmwareAdmittedCondGenuinePrefixDraft.admitted_runtime_cond_original_typed_child_prefix
      transport auxiliary parent cell initial
  have suffix : AdmittedBiosUntil Protected
      (fun state => (before.regs .sp).toNat<(state.regs .sp).toNat)
      remaining (evalCondRun auxiliary before) actual semantic.eval.world after events := by
    simpa only [evalCondRun] using tailSuffix
  exact ⟨auxiliary,remaining,by omega,actualPrefix,suffix,post,wholeSpare,child,wholeStack,compatible⟩

end SectorLisp.X86.FirmwareAdmittedCondObservedEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondObservedEntryDraft.admitted_runtime_cond_ten_observed_typed_entry


namespace SectorLisp.X86.FirmwareAdmittedRuntimeCondObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Apply the original uniform Evcon
Observed IH to the actual SAME suffix extracted after ten instructions.
No Raw child observation is lifted and no matching child result is assumed. -/
theorem admitted_runtime_eval_cond_observed_goal_of_evcon
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evconObserved : AdmittedRuntimeEvconObservedGoal Compatible Protected input output
      limit childReserve clauses environment result events) :
    AdmittedRuntimeEvalObservedGoal Compatible Protected input output limit (max 16 childReserve)
      (.cell address) environment result events := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨auxiliary,remaining,cost,actualPrefix,suffix,post,spare,entry,stack,compatible⟩ :=
    FirmwareAdmittedCondObservedEntryDraft.admitted_runtime_cond_ten_observed_typed_entry
      transport parent cell initial observed
  have childFirst : AdmittedBiosUntil Protected
      (fun state => ((evalCondRun auxiliary before).regs .sp).toNat<(state.regs .sp).toNat)
      remaining (evalCondRun auxiliary before) actual input.eval.world after actualEvents := by
    simpa only [stack] using suffix
  obtain ⟨childPost,rep,eventSound,worldSound,cpu,bios,finalCompatible⟩ :=
    evconObserved (evalCondRun auxiliary before) entry invariant compatible remaining actual
      after actualEvents childFirst
  have originalPost := eval_tail_post_compose (eval_cond_entry_tail_frame post) childPost parent.room.upper
  have raw := admitted_until_erases observed
  exact ⟨originalPost,rep,eventSound,worldSound,bios_until_steps raw,bios_until_raw raw,finalCompatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeCondObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeCondObservedDraft.admitted_runtime_eval_cond_observed_goal_of_evcon


namespace SectorLisp.X86.FirmwareAdmittedCondResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original conditional
resource constructor and its original uniform recursive Evcon goal pair.
The child IHs remain obligations of the full mutual resource recursor. -/
theorem compatible_runtime_eval_resource_conditional_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (budget : SectorLisp.X86.RuntimeEvconResourceBudget policy limit input clauses environment
      output result events childReserve)
    (evcon : AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output
      limit childReserve clauses environment result events ∧
      AdmittedRuntimeEvconObservedGoal Compatible Protected input output
      limit childReserve clauses environment result events) :
    AdmittedRuntimeEvalFirstReturnGoal Compatible Protected input output limit (max 16 childReserve)
      (.cell address) environment result events ∧
    AdmittedRuntimeEvalObservedGoal Compatible Protected input output limit (max 16 childReserve)
      (.cell address) environment result events := by
  exact ⟨FirmwareAdmittedRuntimeCondFirstReturnDraft.admitted_runtime_eval_cond_first_return_goal_of_evcon
      transport cell evcon.1,
    FirmwareAdmittedRuntimeCondObservedDraft.admitted_runtime_eval_cond_observed_goal_of_evcon
      transport cell evcon.2⟩

end SectorLisp.X86.FirmwareAdmittedCondResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCondResourceDraft.compatible_runtime_eval_resource_conditional_original_goals


#print axioms SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.eval_cell_site_frame

#print axioms SectorLisp.X86.FirmwareAdmittedEvalNonQuoteDraft.admitted_eval_nonquote_three_prefix

#print axioms SectorLisp.X86.FirmwareAdmittedEvalCellHeadDraft.admitted_eval_cell_until_cpu_head

#print axioms SectorLisp.X86.FirmwareAdmittedEvalCellObservedDraft.admitted_eval_cell_header7_observed_suffix
