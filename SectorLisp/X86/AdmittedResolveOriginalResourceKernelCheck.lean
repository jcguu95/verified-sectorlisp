import SectorLisp.X86.AdmittedAssocOriginalProvidersKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.ResolveFrames
import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.AdmittedEqFirst17EdgesKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.RuntimeResourceBudget

namespace SectorLisp.X86

/-- The actual PUSH SI329 and CALL Assoc330 write only the four bytes
immediately below the original SP. Every lower byte through the common reader
limit is preserved, including both old names and the future zero suffix. -/
theorem resolve_call_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=329) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (resolveCall before) limit := by
  refine ⟨(resolve_call_registers before).2.2.1,?_⟩
  intro offset inside
  apply resolve_call_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega


end SectorLisp.X86

namespace SectorLisp.X86

structure ResolvedApplyEntry (semantic : AssemblyLisp.EvalState) (before out : State) (function : Ptr) : Prop where
  tail : ApplyTailFrame semantic semantic before out
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  arguments : out.regs .si = before.regs .si
  environment : out.regs .dx = before.regs .dx

/-- A genuinely read-only prefix transports the resolved entry to its original
caller. All source caller words survive, even though arithmetic flags change. -/
theorem resolved_entry_transport {semantic : AssemblyLisp.EvalState} {before middle out : State} {function : Ptr}
    (frame : PairlisControlFrame before middle) (post : ResolvedApplyEntry semantic middle out function) :
    ResolvedApplyEntry semantic before out function := by
  have tail : ApplyTailFrame semantic semantic before out := by
    refine ⟨post.tail.representation,post.tail.code,
      post.tail.stack.trans (congrFun frame.registers .sp),
      post.tail.bx.trans (congrFun frame.registers .bx),post.tail.segments.trans frame.segments,
      post.tail.direction.trans frame.direction,post.tail.interrupt.trans frame.interrupt,
      post.tail.trap.trans frame.trap,?_,post.tail.heapOrder,post.tail.oldHeap⟩
    intro offset above bounded
    have middleAbove : (middle.regs .sp).toNat ≤ offset.toNat := by
      rw [congrFun frame.registers .sp]
      exact above
    have same : loadWord middle .ss offset = loadWord before .ss offset := by
      unfold loadWord
      rw [frame.memory,frame.segments]
    exact (post.tail.callerWords offset middleAbove bounded).trans same
  exact ⟨tail,post.entry,post.functionWord,post.functionBound,
    post.arguments.trans (congrFun frame.registers .si),
    post.environment.trans (congrFun frame.registers .dx)⟩

/-- A complete, genuine recursive Apply post supplies the result; only the
already proved caller frame is transported here. -/
theorem resolved_entry_apply_post {input output : AssemblyLisp.EvalState} {before entry out : State}
    {function result : Ptr} (setup : ResolvedApplyEntry input before entry function)
    (callee : ApplyProcedurePost input output entry out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : ApplyProcedurePost input output before out result :=
  apply_tail_apply_post_compose setup.tail callee upper


end SectorLisp.X86

namespace SectorLisp.X86


/-- The Assoc caller resumes with the real POP SI at 333. -/
def resolveReturnRestore (st : State) := execute (.pop .si) 1 st

structure ResolveReturnFrame (before out : State) : Prop where
  arguments : out.regs .si = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .si → reg ≠ .sp → out.regs reg = before.regs reg
  flags : out.flags = before.flags

theorem resolve_restore_frame (st : State) : ResolveReturnFrame st (resolveReturnRestore st) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  intro reg apartSi apartSp
  cases reg <;> simp_all [resolveReturnRestore,SectorLisp.X86.execute,loadWord,setReg,setIp]

/-- This step reads the actual stack word; no restoration value is supplied
as an instruction specification. All architecture observations are exact. -/
theorem resolve_restore_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 333) :
    ArchitectureCore.Steps 1 st (resolveReturnRestore st) ∧
    (resolveReturnRestore st).ip = 334 ∧ RuntimeCodeLoaded (resolveReturnRestore st) ∧
    (∀ actual, ArchitectureCore.Steps 1 st actual → actual = resolveReturnRestore st) := by
  have step : FullCore.step st = some (resolveReturnRestore st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si)) (length := 1) loaded 333 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 1 st (resolveReturnRestore st) := .succ step (.zero _)
  have ip : (resolveReturnRestore st).ip = 334 := by
    simp [resolveReturnRestore,SectorLisp.X86.execute,setReg,setIp,entry]
  exact ⟨ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    ip,loaded,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- POP changes neither current semantic memory nor frontier/BP. Its AX is
still the result supplied by the separately proved actual Assoc execution. -/
theorem resolve_restore_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (resolveReturnRestore st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,
    rep.heap.children,rep.heap.encoded⟩

end SectorLisp.X86

namespace SectorLisp.X86
private theorem resolve_current_word_two_decrement (sp : Word) (lower : 2 ≤ sp.toNat) :
    (sp - 2).toNat = sp.toNat - 2 := by
  have encodedTwo : BitVec.ofNat 16 2 = (2 : Word) := by decide
  simpa only [encodedTwo] using word_decrement_toNat sp 2 lower
end SectorLisp.X86

namespace SectorLisp.X86.FirmwareAdmittedResolveSixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEqPrefixFrameDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. Four real dispatch instructions and two actual
PUSH/CALL stores construct the original parent nonstopping prefix. All runtime,
spare, saved arguments and heap conditions follow from the original Apply
entry. No lookup success, expected endpoint or six-step trace is an input. -/
def currentResolveDispatch (st : State) := builtinHeader2 (applyDispatch false st)

private theorem current_resolve_high {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.resolve) :
    50<symbol :=
  (AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind

private theorem current_resolve_four {Protected : Address → Prop} {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (bounded : symbol<32768) (code : RuntimeCodeLoaded before) (entry : before.ip=334) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      4 before (currentResolveDispatch before) world world [] := by
  have f1 := eq_apply_test_frame false before
  have f2 := eq_apply_branch_frame false before
  have f3 := eq_prefix_site_frame .limit false (applyDispatch false before)
  have f4 := eq_prefix_site_frame .resolve false (builtinHeader1 (applyDispatch false before))
  have c1 := eq_readonly_sp_code code f1
  have c2 := eq_readonly_sp_code c1 f2
  have c3 := eq_readonly_sp_code c2 f3
  have dispatchIp := apply_atom_dispatch_ip word bounded entry false
  have dispatchWord := (congrFun (apply_dispatch_frame false before).registers .ax).trans word
  have ips := resolve_builtin_dispatch_ips dispatchWord (current_resolve_high kind) bounded dispatchIp
  have p1 := f1.2.2
  have p2 := f2.2.2.trans p1
  have p3 : (builtinHeader1 (applyDispatch false before)).regs .sp=before.regs .sp := by
    simpa only [builtinHeader1,eqPrefixBuiltinSite,builtinSiteLength] using f3.2.2.trans p2
  exact .cpu (by omega) ⟨false,apply_dispatch_site_step code .test entry false⟩
    (eq_readonly_sp_outside f1)
    (.cpu (by change ¬ (before.regs .sp).toNat < ((applyTest false before).regs .sp).toNat; rw [p1]; omega) ⟨false,apply_dispatch_site_step c1 .branch (apply_test_ip false entry) false⟩
      (eq_readonly_sp_outside f2)
      (.cpu (by change ¬ (before.regs .sp).toNat < ((applyDispatch false before).regs .sp).toNat; rw [p2]; omega) ⟨false,builtin_site_step c2 .limit dispatchIp false⟩
        (eq_readonly_sp_outside f3)
        (.cpu (by change ¬ (before.regs .sp).toNat < ((builtinHeader1 (applyDispatch false before)).regs .sp).toNat; rw [p3]; omega) ⟨false,builtin_site_step c3 .resolve ips.1 false⟩
          (eq_readonly_sp_outside f4) (.zero _ _))))

private theorem current_resolve_lower {before : State} {limit : Nat}
    (entry : before.ip=329) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (resolveCall before) limit := by
  refine ⟨(resolve_call_registers before).2.2.1,?_⟩
  intro offset inside
  apply resolve_call_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem current_resolve_two {Protected : Address → Prop} {before : State} {ceiling : Nat}
    {heap : Heap} {next : Nat} (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=329) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (parent : (before.regs .sp).toNat≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      2 before (resolveCall before) world world [] := by
  have first := resolve_current_word_two_decrement (before.regs .sp) (by omega)
  have savedSp : (resolveSave before).regs .sp=before.regs .sp-2 := rfl
  have second := resolve_current_word_two_decrement ((resolveSave before).regs .sp)
    (by rw [savedSp,first]; omega)
  have outsideSave : OutsideInterpreterWriteFrame before (resolveSave before) := by
    have frame := store_word_outside (setReg before .sp (before.regs .sp-2)) .ss
      ss (before.regs .sp-2) (before.regs .si) (by rw [first]; omega)
    intro point outside
    exact frame point outside
  have outsideCall : OutsideInterpreterWriteFrame (resolveSave before) (resolveCall before) := by
    have savedSs : (resolveSave before).segments .ss=0x7c0 := ss
    have frame := store_word_outside
      (setReg (resolveSave before) .sp ((resolveSave before).regs .sp-2)) .ss
      savedSs ((resolveSave before).regs .sp-2) ((resolveSave before).ip+3)
      (by rw [second,savedSp,first]; omega)
    intro point outside
    exact frame point outside
  have layout := stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode : RuntimeCodeLoaded (resolveSave before) := push_runtime_loaded code layout (.reg .si) 1
  have savedIp : (resolveSave before).ip=330 := by
    change before.ip+1=330
    rw [entry]
    rfl
  have firstStep : FullCore.step before=some (resolveSave before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .si)))
      (length := 1) code 329 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (resolveSave before)=some (resolveCall before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 41)))
      (length := 3) savedCode 330 3 savedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have native1 : RuntimeCore.Step before (resolveSave before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices firstStep false⟩
  have native2 : RuntimeCore.Step (resolveSave before) (resolveCall before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices secondStep false⟩
  exact .cpu (by omega) native1 outsideSave
    (.cpu (by rw [savedSp,first]; omega) native2 outsideCall (.zero _ _))

/-- Original full six-step caller interface. Genuine prefix, typed Assoc
calling convention, complete runtime/spare child entry, natural SP decrease,
real entry374 and Compatibility are conclusions, not machine hypotheses. -/
theorem admitted_runtime_apply_resolve_six_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit childReserve symbol : Nat}
    {arguments environment : Ptr}
    (parent : RuntimeApplyEntry semantic before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (initial : Compatible before semantic.eval.world) :
    AdmittedBiosPrefix Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      6 before (resolveCall (currentResolveDispatch before)) semantic.eval.world semantic.eval.world [] ∧
    ResolveAssocPre semantic.eval (currentResolveDispatch before) (resolveCall (currentResolveDispatch before))
      (.atom symbol) arguments environment ∧
    RuntimeCallPre semantic (resolveCall (currentResolveDispatch before)) limit 0 environment ∧
    ((resolveCall (currentResolveDispatch before)).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
    (resolveCall (currentResolveDispatch before)).ip=374 ∧
    Compatible (resolveCall (currentResolveDispatch before)) semantic.eval.world := by
  have dispatchPrefix := current_resolve_four (Protected := Protected) parent.functionWord kind
    parent.functionBound parent.code parent.entry semantic.eval.world
  have dispatchFrame : PairlisControlFrame before (currentResolveDispatch before) :=
    builtin_control_frame_trans (apply_dispatch_frame false before)
      (resolve_builtin_control_frame (applyDispatch false before))
  have dispatchPost := builtin_control_apply_tail_frame parent.representation.runtime.evaluation parent.code dispatchFrame
  have dispatchWord := (congrFun (apply_dispatch_frame false before).registers .ax).trans parent.functionWord
  have dispatchIp : (currentResolveDispatch before).ip=329 :=
    (resolve_builtin_dispatch_ips dispatchWord (current_resolve_high kind) parent.functionBound
      (apply_atom_dispatch_ip parent.functionWord parent.functionBound parent.entry false)).2
  have dispatchRep := runtime_spare_readonly_rep parent.representation dispatchPost.representation
    dispatchFrame.memory dispatchFrame.segments
  have dispatchStack : (currentResolveDispatch before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using congrFun dispatchFrame.registers .sp
  have dispatchRoom := runtime_stack_room_child (output := semantic) (offset := 0)
    (childReserve := max 16 childReserve) parent.room (by omega) dispatchStack rfl
  have dispatchParent := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatchRep dispatchRoom
    dispatchPost.code dispatchFrame.segments (congrFun dispatchFrame.registers .bx)
    dispatchFrame.direction (congrFun dispatchFrame.registers .dx)
  have minimum : 16≤max 16 childReserve := Nat.le_max_left _ _
  have covered : 4≤max 16 childReserve := by omega
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 4) covered
  have keyWord := (congrFun dispatchFrame.registers .ax).trans parent.functionWord
  have argumentWord := (congrFun dispatchFrame.registers .si).trans parent.argumentsWord
  have setup := (resolve_assoc_entry_execution dispatchRep.runtime.evaluation keyWord parent.functionBound
    argumentWord parent.argumentsBound dispatchParent.environmentWord dispatchParent.code dispatchIp
    dispatchParent.cs dispatchParent.ss floor.1 dispatchParent.room.upper floor.2.2).2.1
  have lowerFrame := current_resolve_lower dispatchIp dispatchParent.representation.runtime.evaluation.heap.ds
    dispatchParent.ss floor.1 dispatchParent.room.upper dispatchParent.representation.spare.bounded floor.2.1
  have calledRep := runtime_lower_frame_rep (output := semantic) dispatchRep setup.representation rfl rfl lowerFrame
  have calledStack : (resolveCall (currentResolveDispatch before)).regs .sp=
      (currentResolveDispatch before).regs .sp-BitVec.ofNat 16 4 := by
    rw [setup.stack]
    apply BitVec.eq_of_toNat_eq
    have bound := ((currentResolveDispatch before).regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  have calledRoom := runtime_stack_room_child (output := semantic) (offset := 4) (childReserve := 0)
    dispatchParent.room (by simpa using covered) calledStack rfl
  have calledFrame := resolve_call_registers (currentResolveDispatch before)
  have calledParent := runtime_call_pre_control_frame dispatchParent calledRep calledRoom setup.code
    setup.segments setup.bx setup.direction (calledFrame.2.1 .dx (by decide))
  have spSame := congrFun dispatchFrame.registers .sp
  have first := resolve_current_word_two_decrement ((currentResolveDispatch before).regs .sp) (by have l := floor.1; omega)
  have second := resolve_current_word_two_decrement ((currentResolveDispatch before).regs .sp-2) (by rw [first]; have l := floor.1; omega)
  have natural : ((resolveCall (currentResolveDispatch before)).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack,second,first,spSame]
    omega
  have callPrefix := current_resolve_two (Protected := Protected) (ceiling := (before.regs .sp).toNat)
    dispatchRep.runtime.evaluation.heap dispatchParent.code dispatchIp dispatchParent.cs dispatchParent.ss
    floor.1 dispatchParent.room.upper (by rw [spSame]; exact Nat.le_refl _) semantic.eval.world
  have whole := dispatchPrefix.append_prefix callPrefix
  have six : AdmittedBiosPrefix Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      6 before (resolveCall (currentResolveDispatch before)) semantic.eval.world semantic.eval.world [] := by
    simpa using whole
  exact ⟨six,setup,calledParent,natural,setup.ip,six.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedResolveSixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveSixCurrentDraft.admitted_runtime_apply_resolve_six_prefix

namespace SectorLisp.X86.FirmwareAdmittedResolveFullPrefixCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedResolveSixCurrentDraft FirmwareAdmittedAssocFirstCurrentDraft

/- SOURCE_ONLY / UNCOMPILED / NONIMPORT. Requires genuine original six-step
and full Assoc First providers, plus the real pure ResolveReturn/ResolveEntryFrame
interfaces. The actual child-return prefix retains original SP/world/resources.
No lookup-machine or recursive Apply success is supplied by the caller. -/

private theorem current_resolve_post_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The derived actual Assoc post and genuine POP SI supply a resolved Apply
entry. The original argument word comes from the real saved slot; caller
words survive the actual stores and readonly lookup. No recursive Apply
post or desired restored arguments are assumed. -/
theorem current_resolve_post_bridge {semantic : AssemblyLisp.EvalState}
    {before returned : State} {key arguments environment function : Ptr}
    (setup : ResolveAssocPre semantic before (resolveCall before) key arguments environment)
    (post : AssocPost (resolveCall before) returned semantic.data.heap semantic.data.next function)
    (argumentWord : before.regs .si=encodePtr arguments) :
    ResolvedApplyEntry semantic before (resolveReturnRestore returned) function := by
  have returnedRep := eval_memory_assoc setup.representation post
  have restoredRep := resolve_restore_eval_memory returnedRep
  have returnedCode : RuntimeCodeLoaded returned := by
    intro index inside
    simpa only [post.memory,post.segments] using setup.code index inside
  have returnedIp : returned.ip=333 := post.returned.trans setup.returnWord
  have restored := resolve_restore_steps returnedCode returnedIp
  have frame := resolve_restore_frame returned
  have stack : (resolveReturnRestore returned).regs .sp=before.regs .sp := by
    rw [frame.stack,post.stack,setup.stack]
    simp only [←BitVec.add_assoc,current_resolve_post_cancel]
  have saved : loadWord returned .ss (returned.regs .sp)=encodePtr arguments := by
    rw [post.stack]
    unfold loadWord
    rw [post.memory,post.segments]
    exact setup.savedArguments
  have tail : ApplyTailFrame semantic semantic before (resolveReturnRestore returned) := by
    refine ⟨restoredRep,restored.2.2.1,stack,
      (frame.registers .bx (by decide) (by decide)).trans
        ((post.registers .bx (by decide) (by decide) (by decide) (by decide)).trans setup.bx),
      frame.segments.trans (post.segments.trans setup.segments),?_,?_,?_,?_,Nat.le_refl _,?_⟩
    · exact (congrArg (fun flags => flags.direction) frame.flags).trans (post.direction.trans setup.direction)
    · exact (congrArg (fun flags => flags.interrupt) frame.flags).trans (post.interrupt.trans setup.interrupt)
    · exact (congrArg (fun flags => flags.trap) frame.flags).trans (post.trap.trans setup.trap)
    · intro offset above bounded
      have same : loadWord (resolveReturnRestore returned) .ss offset=loadWord (resolveCall before) .ss offset := by
        unfold loadWord
        rw [frame.memory,frame.segments,post.memory,post.segments]
      exact same.trans (setup.callerWords offset above bounded)
    · intro address old
      rfl
  exact ⟨tail,restored.2.1,
    (frame.registers .ax (by decide) (by decide)).trans post.resultWord,post.resultBound,
    frame.arguments.trans (saved.trans argumentWord.symm),
    (frame.registers .dx (by decide) (by decide)).trans
      ((post.registers .dx (by decide) (by decide) (by decide) (by decide)).trans
        ((resolve_call_registers before).2.1 .dx (by decide)))⟩


/-- Full original resolve prefix reaches recursive Apply with the actual
looked-up function, original arguments/environment/SP, complete runtime spare,
and Compatibility. The exact finite count is a semantic conclusion. -/
theorem admitted_runtime_apply_resolve_full_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit childReserve symbol : Nat}
    {arguments environment function : Ptr}
    (parent : RuntimeApplyEntry semantic before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment function)
    (initial : Compatible before semantic.eval.world) :
    ∃ misses child, AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment function misses ∧
      AdmittedBiosPrefix Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        (4*misses+15) before child semantic.eval.world semantic.eval.world [] ∧
      ResolvedApplyEntry semantic.eval before child function ∧
      RuntimeApplyEntry semantic child limit childReserve function arguments environment ∧
      Compatible child semantic.eval.world := by
  obtain ⟨six,setup,calledParent,calledNatural,calledIp,calledCompatible⟩ :=
    admitted_runtime_apply_resolve_six_prefix transport parent kind initial
  obtain ⟨misses,returned,counted,assocFirst,assocPost,returnedRep,assocCpu,assocBios,returnedCompatible⟩ :=
    admitted_runtime_assoc_semantic_first_return transport semantic.eval.world lookup
      calledParent.representation calledParent.code setup.ip setup.keyBound setup.keyWord setup.environmentWord
      calledParent.bx (calledParent.es.trans calledParent.representation.runtime.evaluation.heap.ds.symm)
      calledParent.direction calledParent.cs calledParent.ss
      (by simpa using calledParent.room.lower) calledParent.room.upper calledCompatible
  have assocPrefix := admitted_child_until_parent_prefix
    (parentHalt := fun machine : State => (before.regs .sp).toNat<(machine.regs .sp).toNat)
    (childHalt := fun machine : State => ((resolveCall (currentResolveDispatch before)).regs .sp).toNat<(machine.regs .sp).toNat)
    (by intro machine crossed; rw [calledNatural]; omega) assocFirst
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [assocPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    rw [calledNatural]
    have lower := parent.room.lower
    have upper := parent.room.upper
    omega
  have returnedCode : RuntimeCodeLoaded returned := by
    intro index inside
    simpa only [assocPost.memory,assocPost.segments] using setup.code index inside
  have returnedIp : returned.ip=333 := assocPost.returned.trans setup.returnWord
  have popStep : FullCore.step returned=some (resolveReturnRestore returned) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si)) (length := 1)
      returnedCode 333 1 returnedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have nativePop : RuntimeCore.Step returned (resolveReturnRestore returned) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices popStep false⟩
  have restoreFrame := resolve_restore_frame returned
  have outsidePop : OutsideInterpreterWriteFrame returned (resolveReturnRestore returned) := by
    intro point outside
    exact congrFun restoreFrame.memory point
  have popPrefix : AdmittedBiosPrefix Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      1 returned (resolveReturnRestore returned) semantic.eval.world semantic.eval.world [] :=
    .cpu (by rw [returnedNat]; omega) nativePop outsidePop (.zero _ _)
  have restoredCompatible := transport.cpu returnedCompatible nativePop outsidePop
  have rep := runtime_spare_readonly_rep returnedRep (resolve_restore_eval_memory returnedRep.runtime.evaluation)
    restoreFrame.memory restoreFrame.segments
  have dispatchFrame : PairlisControlFrame before (currentResolveDispatch before) :=
    builtin_control_frame_trans (apply_dispatch_frame false before)
      (resolve_builtin_control_frame (applyDispatch false before))
  have argumentsWord := (congrFun dispatchFrame.registers .si).trans parent.argumentsWord
  have localPost := current_resolve_post_bridge setup assocPost argumentsWord
  have resolved := resolved_entry_transport dispatchFrame localPost
  have stack : (resolveReturnRestore returned).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using resolved.tail.stack
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := childReserve)
    parent.room (by simpa using Nat.le_max_right 16 childReserve) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre rep room resolved.tail.code
    resolved.tail.segments resolved.tail.bx resolved.tail.direction resolved.environment
  have child : RuntimeApplyEntry semantic (resolveReturnRestore returned) limit childReserve function arguments environment :=
    ⟨common,resolved.entry,resolved.functionWord,resolved.functionBound,
      resolved.arguments.trans parent.argumentsWord,parent.argumentsBound⟩
  have whole := (six.append_prefix assocPrefix).append_prefix popPrefix
  have cost : 6+(4*misses+8)+1=4*misses+15 := by omega
  exact ⟨misses,resolveReturnRestore returned,counted,by simpa only [cost,List.nil_append] using whole,
    resolved,child,restoredCompatible⟩

end SectorLisp.X86.FirmwareAdmittedResolveFullPrefixCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveFullPrefixCurrentDraft.admitted_runtime_apply_resolve_full_prefix

namespace SectorLisp.X86.FirmwareAdmittedResolveObservedDispatchCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/-- The native four-state endpoint uses only real Apply/Builtin definitions. -/
def resolvePrefix (auxiliary : Bool) (st : State) := builtinHeader2 (applyDispatch auxiliary st)

private theorem prefix_control (st : State) (auxiliary : Bool) :
    PairlisControlFrame st (resolvePrefix auxiliary st) :=
  builtin_control_frame_trans (apply_dispatch_frame auxiliary st)
    (resolve_builtin_control_frame (applyDispatch auxiliary st))

private theorem compare_equal {before after : State}
    (frame : PairlisControlFrame before after) (ip : after.ip=before.ip) :
    builtinHeader1 after=builtinHeader1 before := by
  rcases before with ⟨regs,segments,oldIp,flags,memory⟩
  rcases after with ⟨newRegs,newSegments,newIp,newFlags,newMemory⟩
  rcases frame with ⟨sameMemory,sameSegments,sameRegs,direction,interrupt,trap⟩
  dsimp only at sameMemory sameSegments sameRegs ip direction interrupt trap
  cases sameMemory
  cases sameSegments
  cases sameRegs
  cases ip
  rcases flags with ⟨carry,parity,auxiliary,zero,sign,overflow,df,iflag,tf⟩
  rcases newFlags with ⟨newCarry,newParity,newAuxiliary,newZero,newSign,newOverflow,newDf,newIf,newTf⟩
  simp_all [builtinHeader1,builtinSiteInstruction,RuntimeCore.execute,aluFlags,setFlags,setIp]

private theorem prefix_auxiliary {st : State} {symbol : Nat}
    (word : st.regs .ax=encodePtr (.atom symbol)) (bounded : symbol<32768)
    (entry : st.ip=334) (auxiliary : Bool) : resolvePrefix auxiliary st=resolvePrefix false st := by
  have first := apply_dispatch_frame false st
  have second := apply_dispatch_frame auxiliary st
  have frame : PairlisControlFrame (applyDispatch false st) (applyDispatch auxiliary st) :=
    ⟨second.memory.trans first.memory.symm,second.segments.trans first.segments.symm,
      second.registers.trans first.registers.symm,second.direction.trans first.direction.symm,
      second.interrupt.trans first.interrupt.symm,second.trap.trans first.trap.symm⟩
  have ip := (apply_atom_dispatch_ip word bounded entry auxiliary).trans
    (apply_atom_dispatch_ip word bounded entry false).symm
  exact congrArg (fun state => RuntimeCore.execute false (builtinSiteInstruction .resolve) 2 state)
    (compare_equal frame ip)

/- NONIMPORT / SOURCE_ONLY. Actual SAME TEST/JNS/CMP/JA heads preserve the
original suffix; public pure frames construct the typed dispatch parent afterward.
Requires the uniquely qualified shared CPU-choice provider, never its duplicate. -/
private theorem current_builtin_fixed_head
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : BuiltinSite)
    (entry : before.ip=BitVec.ofNat 16 (builtinSiteOffset site)) (active : ¬halt before)
    (notEqual : site≠.equalTest) (notAtom : site≠.atomTest) (notFalse : site≠.falseValue)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧ AdmittedBiosUntil Protected halt remaining
      (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before)
      out world after events ∧
      Compatible (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before) world := by
  obtain ⟨selected,remaining,cost,frame,tail⟩ := admitted_until_cpu_choices_head
    (fun selected => by
      have step := builtin_site_step code site entry selected
      rw [builtin_site_action_fixed site selected before notEqual notAtom notFalse] at step
      exact step) active run
  have actualStep : RuntimeCore.Step before
      (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    refine ⟨selected,?_⟩
    have step := builtin_site_step code site entry selected
    rw [builtin_site_action_fixed site selected before notEqual notAtom notFalse] at step
    exact step
  exact ⟨remaining,cost,tail,transport.cpu initial actualStep frame⟩

private theorem current_apply_dispatch_head
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (applyDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (applyDispatch auxiliary before) ∧ PairlisControlFrame before (applyDispatch auxiliary before) ∧
      (applyTest auxiliary before).ip=336 ∧ ArchitectureCore.Steps 2 before (applyDispatch auxiliary before) ∧
      Compatible (applyDispatch auxiliary before) world := by
  obtain ⟨auxiliary,c1,cost1,outside1,tail1⟩ := admitted_until_cpu_choices_head
    (fun auxiliary => apply_dispatch_site_step code .test entry auxiliary) (excluded before bounded) run
  change AdmittedBiosUntil Protected halt c1 (applyTest auxiliary before) out world after events at tail1
  have testCompatible := transport.cpu initial ⟨auxiliary,apply_dispatch_site_step code .test entry auxiliary⟩ outside1
  have first : EvalReadOnly before (applyTest auxiliary before) := eval_atom_test_frame auxiliary before
  have testCode : RuntimeCodeLoaded (applyTest auxiliary before) := by
    intro index inside
    simpa only [first.memory,first.segments] using code index inside
  obtain ⟨branchAux,remaining,cost2,outside2,tail2⟩ := admitted_until_cpu_choices_head
    (fun branchAux => apply_dispatch_site_step testCode .branch (apply_test_ip auxiliary entry) branchAux)
    (excluded _ (by simpa only [congrFun first.registers .sp] using bounded)) tail1
  change AdmittedBiosUntil Protected halt remaining (applyDispatch auxiliary before) out world after events at tail2
  have final := apply_dispatch_frame auxiliary before
  have finalCode : RuntimeCodeLoaded (applyDispatch auxiliary before) := by
    intro index inside
    simpa only [final.memory,final.segments] using code index inside
  exact ⟨auxiliary,remaining,by omega,tail2,finalCode,final,apply_test_ip auxiliary entry,
    apply_dispatch_steps code entry auxiliary,
    transport.cpu testCompatible
      ⟨branchAux,apply_dispatch_site_step testCode .branch (apply_test_ip auxiliary entry) branchAux⟩ outside2⟩

/-- Actual CMP251/JA254 consume two instructions of the original first-stop
trace. Bounded high symbol identity derives resolve329; both input stack
heights remain below the outer ceiling and the same remainder is retained. -/
theorem builtin_resolve_bounded_until {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (high : 50<symbol) (symbolBound : symbol<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=251)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (builtinHeader2 before) actual world after events ∧
      RuntimeCodeLoaded (builtinHeader2 before) ∧ PairlisControlFrame before (builtinHeader2 before) ∧
      (builtinHeader2 before).ip=329 ∧ Compatible (builtinHeader2 before) world := by
  have ips := resolve_builtin_dispatch_ips word high symbolBound entry
  obtain ⟨count1,cost1,tail1,firstCompatible⟩ := current_builtin_fixed_head code .limit entry (excluded _ bounded)
    (by decide) (by decide) (by decide) transport initial observed
  change AdmittedBiosUntil Protected halt count1 (builtinHeader1 before) actual world after events at tail1
  have firstFrame : (builtinHeader1 before).memory=before.memory ∧
      (builtinHeader1 before).segments=before.segments := by
    simpa only [builtinHeader1,builtinSiteLength] using builtin_site_memory_frame .limit false before
  have firstCode : RuntimeCodeLoaded (builtinHeader1 before) := by
    intro index inside
    simpa only [firstFrame.1,firstFrame.2] using code index inside
  have firstSp : (builtinHeader1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨remaining,cost2,tail2,finalCompatible⟩ := current_builtin_fixed_head firstCode .resolve ips.1
    (excluded _ (by simpa only [firstSp] using bounded)) (by decide) (by decide) (by decide) transport firstCompatible tail1
  change AdmittedBiosUntil Protected halt remaining (builtinHeader2 before) actual world after events at tail2
  have frame := resolve_builtin_control_frame before
  have outCode : RuntimeCodeLoaded (builtinHeader2 before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨remaining,by omega,tail2,outCode,frame,ips.2,finalCompatible⟩

/-- Every arbitrary actual named-function Apply trace consumes its own
TEST/JNS/CMP/JA four-instruction dispatch. The observed TEST AF is recovered;
the real CMP overwrites arithmetic flags and proves equality with the canonical
resolve prefix. Same actual world/events/endpoint and guarded tail survive. -/
theorem apply_resolve_bounded_until {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop} {ceiling count symbol : Nat}
    {semantic : AssemblyLisp.EvalState} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (word : before.regs .ax=encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (symbolBound : symbol<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected halt remaining (resolvePrefix false before) actual world after events ∧
      ApplyTailFrame semantic semantic before (resolvePrefix false before) ∧
      (resolvePrefix false before).ip=329 ∧ Compatible (resolvePrefix false before) world := by
  obtain ⟨auxiliary,headerCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,target,dispatchRun,dispatchCompatible⟩ :=
    current_apply_dispatch_head code entry bounded excluded transport initial observed
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have dispatchSp : (applyDispatch auxiliary before).regs .sp=before.regs .sp :=
    congrFun dispatchFrame.registers .sp
  have dispatchIp := apply_atom_dispatch_ip word symbolBound entry auxiliary
  obtain ⟨remaining,headerCost,tail,headerCode,headerFrame,headerIp,headerCompatible⟩ :=
    builtin_resolve_bounded_until dispatchWord ((AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind) symbolBound dispatchCode dispatchIp
      (by simpa only [dispatchSp] using bounded) excluded transport dispatchCompatible dispatchTail
  change AdmittedBiosUntil Protected halt remaining (resolvePrefix auxiliary before) actual world after events at tail
  change Compatible (resolvePrefix auxiliary before) world at headerCompatible
  rw [prefix_auxiliary word symbolBound entry auxiliary] at tail headerCompatible
  have complete := builtin_control_apply_tail_frame rep code (prefix_control before false)
  have finalIp : (resolvePrefix false before).ip=329 := by
    change (resolvePrefix auxiliary before).ip=329 at headerIp
    simpa only [prefix_auxiliary word symbolBound entry auxiliary] using headerIp
  exact ⟨remaining,by omega,tail,complete,finalIp,headerCompatible⟩

/-- The observed resolve329 prefix derives its own full common call pre.
Read-only memory/control transport retains names/spare, environment and the
whole parent stack allowance for the later real PUSH/CALL Assoc stores. -/
theorem runtime_apply_resolve_observed_dispatch {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count symbol : Nat}
    {arguments environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected halt remaining (resolvePrefix false before) actual world after events ∧
      ApplyTailFrame semantic.eval semantic.eval before (resolvePrefix false before) ∧
      RuntimeCallPre semantic (resolvePrefix false before) limit reserve environment ∧
      (resolvePrefix false before).ip=329 ∧ Compatible (resolvePrefix false before) world := by
  have symbolBound : symbol<32768 := parent.functionBound
  obtain ⟨remaining,cost,tail,post,ip,compatible⟩ := apply_resolve_bounded_until parent.representation.runtime.evaluation
    parent.functionWord kind symbolBound parent.code parent.entry bounded excluded transport initial observed
  have frame := prefix_control before false
  have rep := runtime_spare_readonly_rep parent.representation post.representation frame.memory frame.segments
  have stack : (resolvePrefix false before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using congrFun frame.registers .sp
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := reserve)
    parent.room (by omega) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre rep room post.code frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  exact ⟨remaining,cost,tail,post,common,ip,compatible⟩

end SectorLisp.X86.FirmwareAdmittedResolveObservedDispatchCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveObservedDispatchCurrentDraft.runtime_apply_resolve_observed_dispatch

namespace SectorLisp.X86.FirmwareAdmittedResolveObservedAssocCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft

/- NONIMPORT / SOURCE_ONLY. Actual PUSH329/CALL330 SAME CPU heads retain
both intrinsic Outside frames and the original parent suffix. Pure original
resource producers derive calledParent; no lookup-result premise is added. -/
private theorem current_full_head
    {Protected : Address → Prop} {halt : State → Prop} {count : Nat} {before expected out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (step : FullCore.step before=some expected) (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧ AdmittedBiosUntil Protected halt remaining expected out world after events := by
  obtain ⟨auxiliary,remaining,cost,outside,tail⟩ := admitted_until_cpu_choices_head
    (ArchitectureCore.full_step_all_choices step) active run
  exact ⟨remaining,cost,tail⟩

/-- Actual PUSH SI329/CALL330 consume two steps of the original first-stop
trace. The genuine saved-word store protects code; its no-wrap decrement
derives the next active input. The same Assoc374 remainder is retained. -/
theorem resolve_call_bounded_until {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=329)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (resolveCall before) actual world after events := by
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode := push_runtime_loaded code layout (.reg .si) 1
  have savedIp : (resolveSave before).ip=330 := by
    change before.ip+1=330
    rw [entry]
    rfl
  have savedNat : ((resolveSave before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    change (before.regs .sp-2).toNat=_
    exact resolve_current_word_two_decrement (before.regs .sp) (by omega)
  have save : FullCore.step before=some (resolveSave before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .si)))
      (length := 1) code 329 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have call : FullCore.step (resolveSave before)=some (resolveCall before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 41)))
      (length := 3) savedCode 330 3 savedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨count1,cost1,tail1⟩ := current_full_head save (excluded _ bounded) observed
  obtain ⟨remaining,cost2,tail2⟩ := current_full_head call
    (excluded _ (by rw [savedNat]; omega)) tail1
  exact ⟨remaining,by omega,tail2⟩

/-- An actual resolve329 common entry supplies Assoc374's typed saved-argument
and return333 frame. Shared parent allowance covers the two real stores;
the lower-frame footprint derives full runtime names/spare and zero-reserve
common callee resources. No lookup result or callee completion is assumed. -/
theorem runtime_resolve_observed_assoc_entry {Protected : Address → Prop} {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {key arguments environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment)
    (entry : before.ip=329) (covered : 4≤reserve)
    (keyWord : before.regs .ax=encodePtr key) (keyBound : PtrInHeap semantic.eval.data.next key)
    (argumentWord : before.regs .si=encodePtr arguments)
    (argumentBound : PtrInHeap semantic.eval.data.next arguments)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      AdmittedBiosUntil Protected halt remaining (resolveCall before) actual world after events ∧
      ResolveAssocPre semantic.eval before (resolveCall before) key arguments environment ∧
      RuntimeCallPre semantic (resolveCall before) limit 0 environment := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) covered
  obtain ⟨remaining,cost,tail⟩ := resolve_call_bounded_until parent.code entry parent.cs parent.ss
    floor.1 parent.room.upper bounded excluded observed
  have setup := resolve_assoc_entry_execution parent.representation.runtime.evaluation keyWord keyBound
    argumentWord argumentBound parent.environmentWord parent.code entry parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2
  have lowerFrame := resolve_call_runtime_lower_frame entry parent.representation.runtime.evaluation.heap.ds
    parent.ss floor.1 parent.room.upper parent.representation.spare.bounded floor.2.1
  have rep := runtime_lower_frame_rep (output := semantic) parent.representation setup.2.1.representation
    rfl rfl lowerFrame
  have stack : (resolveCall before).regs .sp=before.regs .sp-BitVec.ofNat 16 4 := by
    rw [setup.2.1.stack]
    apply BitVec.eq_of_toNat_eq
    have wordBound := (before.regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  have room := runtime_stack_room_child (output := semantic) (offset := 4) (childReserve := 0)
    parent.room (by simpa using covered) stack rfl
  have frame := resolve_call_registers before
  have common := runtime_call_pre_control_frame parent rep room setup.2.1.code setup.2.1.segments
    setup.2.1.bx setup.2.1.direction (frame.2.1 .dx (by decide))
  exact ⟨remaining,cost,tail,setup.2.1,common⟩

end SectorLisp.X86.FirmwareAdmittedResolveObservedAssocCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveObservedAssocCurrentDraft.runtime_resolve_observed_assoc_entry

namespace SectorLisp.X86.FirmwareAdmittedResolveObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedResolveObservedDispatchCurrentDraft

/- NONIMPORT / SOURCE_ONLY. Required native draft parents are the actual205
observed4, actual101 observedPUSH/CALL2 and genuine179 full6. Existing pure
ResolveEntryFrame/ResolveReturn and actual AssocSemanticObservedFirstReturn
provide post calibration only after the admitted child cut is constructed.
No invalid RuntimeResolveObservedEntry/ApplyResolveDispatch import is used. -/
private theorem current_full_compatible_head
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before expected out : State} {world after : BiosWorld} {events : List BiosEvent}
    (step : FullCore.step before=some expected) (active : ¬halt before)
    (transport : AdmittedCompatibleTransport Compatible Protected) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      AdmittedBiosUntil Protected halt remaining expected out world after events ∧ Compatible expected world := by
  obtain ⟨auxiliary,remaining,cost,outside,tail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
      (ArchitectureCore.full_step_all_choices step) active run
  exact ⟨remaining,cost,tail,transport.cpu initial
    ⟨auxiliary,ArchitectureCore.full_step_all_choices step auxiliary⟩ outside⟩

private theorem resolve_observed_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The derived actual Assoc post and genuine POP SI supply a resolved Apply
entry. The original argument word comes from the real saved slot; caller
words survive the actual stores and readonly lookup. No recursive Apply
post or desired restored arguments are assumed. -/
private theorem current_return_bridge {semantic : AssemblyLisp.EvalState}
    {before returned : State} {key arguments environment function : Ptr}
    (setup : ResolveAssocPre semantic before (resolveCall before) key arguments environment)
    (post : AssocPost (resolveCall before) returned semantic.data.heap semantic.data.next function)
    (argumentWord : before.regs .si=encodePtr arguments) :
    ResolvedApplyEntry semantic before (resolveReturnRestore returned) function := by
  have returnedRep := eval_memory_assoc setup.representation post
  have restoredRep := resolve_restore_eval_memory returnedRep
  have returnedCode : RuntimeCodeLoaded returned := by
    intro index inside
    simpa only [post.memory,post.segments] using setup.code index inside
  have returnedIp : returned.ip=333 := post.returned.trans setup.returnWord
  have restored := resolve_restore_steps returnedCode returnedIp
  have frame := resolve_restore_frame returned
  have stack : (resolveReturnRestore returned).regs .sp=before.regs .sp := by
    rw [frame.stack,post.stack,setup.stack]
    simp only [←BitVec.add_assoc,resolve_observed_cancel]
  have saved : loadWord returned .ss (returned.regs .sp)=encodePtr arguments := by
    rw [post.stack]
    unfold loadWord
    rw [post.memory,post.segments]
    exact setup.savedArguments
  have tail : ApplyTailFrame semantic semantic before (resolveReturnRestore returned) := by
    refine ⟨restoredRep,restored.2.2.1,stack,
      (frame.registers .bx (by decide) (by decide)).trans
        ((post.registers .bx (by decide) (by decide) (by decide) (by decide)).trans setup.bx),
      frame.segments.trans (post.segments.trans setup.segments),?_,?_,?_,?_,Nat.le_refl _,?_⟩
    · exact (congrArg (fun flags => flags.direction) frame.flags).trans (post.direction.trans setup.direction)
    · exact (congrArg (fun flags => flags.interrupt) frame.flags).trans (post.interrupt.trans setup.interrupt)
    · exact (congrArg (fun flags => flags.trap) frame.flags).trans (post.trap.trans setup.trap)
    · intro offset above bounded
      have same : loadWord (resolveReturnRestore returned) .ss offset=loadWord (resolveCall before) .ss offset := by
        unfold loadWord
        rw [frame.memory,frame.segments,post.memory,post.segments]
      exact same.trans (setup.callerWords offset above bounded)
    · intro address old
      rfl
  exact ⟨tail,restored.2.1,
    (frame.registers .ax (by decide) (by decide)).trans post.resultWord,post.resultBound,
    frame.arguments.trans (saved.trans argumentWord.symm),
    (frame.registers .dx (by decide) (by decide)).trans
      ((post.registers .dx (by decide) (by decide) (by decide) (by decide)).trans
        ((resolve_call_registers before).2.1 .dx (by decide)))⟩

theorem admitted_runtime_apply_resolve_observed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected) {semantic : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit childReserve symbol count : Nat}
    {arguments environment function : Ptr} {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment function)
    (initial : Compatible before semantic.eval.world)
    (observed : AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual semantic.eval.world after events) :
    ∃ misses remaining child,
      AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment function misses ∧
      count=4*misses+15+remaining ∧
      AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining child actual semantic.eval.world after events ∧
      ResolvedApplyEntry semantic.eval before child function ∧
      RuntimeApplyEntry semantic child limit childReserve function arguments environment ∧
      Compatible child semantic.eval.world := by
  have excluded : ∀ machine : State, (machine.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(machine.regs .sp).toNat := by
    intro machine below crossed
    omega
  obtain ⟨assocPrefixCount,dispatchCost,dispatchTail,dispatchPost,dispatchParent,dispatchIp,dispatchCompatible⟩ :=
    FirmwareAdmittedResolveObservedDispatchCurrentDraft.runtime_apply_resolve_observed_dispatch
      parent kind (Nat.le_refl _) excluded transport initial observed
  have dispatchFrame := builtin_control_frame_trans (apply_dispatch_frame false before)
    (resolve_builtin_control_frame (applyDispatch false before))
  have dispatchSp : (resolvePrefix false before).regs .sp=before.regs .sp :=
    congrFun dispatchFrame.registers .sp
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans parent.functionWord
  have argumentsWord := (congrFun dispatchFrame.registers .si).trans parent.argumentsWord
  have minimum : 16≤max 16 childReserve := Nat.le_max_left _ _
  have covered : 4≤max 16 childReserve := by omega
  obtain ⟨sixPrefix,setup,calledParent,calledNat,calledIp,calledCompatible⟩ :=
    FirmwareAdmittedResolveSixCurrentDraft.admitted_runtime_apply_resolve_six_prefix transport parent kind initial
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 4) covered
  obtain ⟨assocSuffixCount,setupCost,assocSuffix⟩ :=
    FirmwareAdmittedResolveObservedAssocCurrentDraft.resolve_call_bounded_until
      (ceiling := (before.regs .sp).toNat) dispatchParent.code dispatchIp dispatchParent.cs dispatchParent.ss
      floor.1 dispatchParent.room.upper
      (by simpa only [dispatchSp] using (Nat.le_refl (before.regs .sp).toNat)) excluded dispatchTail
  change ((resolveCall (resolvePrefix false before)).regs .sp).toNat=(before.regs .sp).toNat-4 at calledNat
  have endpoint : ((resolveCall (resolvePrefix false before)).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped (admitted_until_erases observed)
    rw [calledNat]
    omega
  obtain ⟨assocCount,restoreCount,returned,next,prefixEvents,tailEvents,cutCost,eventOrder,first,guarded,last⟩ :=
    admitted_until_first_cut (childHalt := fun machine => ((resolveCall (resolvePrefix false before)).regs .sp).toNat<
      (machine.regs .sp).toNat) assocSuffix endpoint
  obtain ⟨misses,counted,assocCost,assocPost,returnedRep,worldSame,eventsSame,assocCpu,assocBios⟩ :=
    runtime_assoc_semantic_observed_first_return lookup calledParent.representation calledParent.code setup.ip
      setup.keyBound setup.keyWord setup.environmentWord calledParent.bx
      (calledParent.es.trans calledParent.representation.runtime.evaluation.heap.ds.symm)
      calledParent.direction calledParent.cs calledParent.ss (by simpa using calledParent.room.lower)
      calledParent.room.upper (admitted_until_erases first)
  have returnedCompatible := guarded.compatible transport calledCompatible
  rw [worldSame] at last returnedCompatible
  rw [eventsSame,List.nil_append] at eventOrder
  rw [←eventOrder] at last
  have returnedIp : returned.ip=333 := assocPost.returned.trans setup.returnWord
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [assocPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    change (((resolveCall (resolvePrefix false before)).regs .sp).toNat + (2 : Word).toNat) % 2^16 =
      (before.regs .sp).toNat-2
    rw [calledNat,two]
    have lower := parent.room.lower
    have upper := parent.room.upper
    omega
  have returnedCode : RuntimeCodeLoaded returned := by
    intro index inside
    simpa only [assocPost.memory,assocPost.segments] using setup.code index inside
  have pop : FullCore.step returned=some (resolveReturnRestore returned) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si)) (length := 1)
      returnedCode 333 1 returnedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨remaining,popCost,tail,restoredCompatible⟩ := current_full_compatible_head pop
    (excluded returned (by rw [returnedNat]; omega)) transport returnedCompatible last
  have restoredFrame := resolve_restore_frame returned
  have rep := runtime_spare_readonly_rep returnedRep (resolve_restore_eval_memory returnedRep.runtime.evaluation)
    restoredFrame.memory restoredFrame.segments
  have localPost := current_return_bridge setup assocPost argumentsWord
  have resolved := resolved_entry_transport dispatchFrame localPost
  have stack : (resolveReturnRestore returned).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using resolved.tail.stack
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := childReserve)
    parent.room (by simpa using (Nat.le_max_right 16 childReserve)) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre rep room resolved.tail.code
    resolved.tail.segments resolved.tail.bx resolved.tail.direction resolved.environment
  have child : RuntimeApplyEntry semantic (resolveReturnRestore returned) limit childReserve function arguments environment :=
    ⟨common,resolved.entry,resolved.functionWord,resolved.functionBound,
      resolved.arguments.trans parent.argumentsWord,parent.argumentsBound⟩
  exact ⟨misses,remaining,resolveReturnRestore returned,counted,by omega,tail,resolved,child,restoredCompatible⟩

/-- Original full contextual Observed goal. The uniform child Observed IH
consumes only the actual SAME suffix; lookup and POP restore the original
caller SP/environment/arguments. The IH remains an external recursor duty. -/
theorem admitted_runtime_apply_resolve_observed_goal_of_callee
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit childReserve symbol : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (callee : ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit childReserve function arguments environment result events) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit (max 16 childReserve) (.atom symbol) arguments environment result events := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨misses,remaining,child,counted,cost,tail,setup,entry,childCompatible⟩ :=
    admitted_runtime_apply_resolve_observed_entry transport parent kind lookup initial observed
  have firstChild : AdmittedBiosUntil Protected
      (fun machine => (child.regs .sp).toNat<(machine.regs .sp).toNat)
      remaining child actual input.eval.world after actualEvents := by
    simpa only [setup.tail.stack] using tail
  obtain ⟨post,rep,eventSound,worldSound,cpu,bios,compatible⟩ :=
    callee child entry invariant childCompatible remaining actual after actualEvents firstChild
  exact ⟨resolved_entry_apply_post setup post parent.room.upper,rep,eventSound,worldSound,
    bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),compatible⟩

end SectorLisp.X86.FirmwareAdmittedResolveObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveObservedCurrentDraft.admitted_runtime_apply_resolve_observed_entry
#print axioms SectorLisp.X86.FirmwareAdmittedResolveObservedCurrentDraft.admitted_runtime_apply_resolve_observed_goal_of_callee

namespace SectorLisp.X86.FirmwareAdmittedResolveOriginalGoalsCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedResolveFullPrefixCurrentDraft FirmwareAdmittedResolveObservedCurrentDraft

/- SOURCE_ONLY / UNCOMPILED / NONIMPORT. Full original uniform recursive
Apply goals. First uses only the genuine original prefix and the original
uniform admitted child First IH; Observed independently uses the actual SAME
cut and original uniform admitted child Observed IH. No raw-run inverse. -/
theorem admitted_runtime_apply_resolve_original_first_goal_of_callee
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit childReserve symbol : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (callee : AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit childReserve
      function arguments environment result events) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events := by
  intro before parent invariant initial
  obtain ⟨misses,child,counted,actualPrefix,setup,entry,childCompatible⟩ :=
    admitted_runtime_apply_resolve_full_prefix transport parent kind lookup initial
  obtain ⟨childCount,out,next,actualEvents,childFirst,childPost,spare,eventSound,worldSound,childCpu,childBios,compatible⟩ :=
    callee child entry invariant childCompatible
  have same : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      childCount child out input.eval.world next actualEvents := by
    simpa only [setup.tail.stack] using childFirst
  have whole : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      ((4*misses+15)+childCount) before out input.eval.world next actualEvents := by
    simpa only [List.nil_append] using actualPrefix.append_until same
  have post := resolved_entry_apply_post setup childPost parent.room.upper
  have models := admitted_until_actual_models whole
  exact ⟨(4*misses+15)+childCount,out,next,actualEvents,whole,post,spare,
    eventSound,worldSound,models.2,models.1,compatible⟩

/-- Two independent original full goals retain the two legal uniform child
IHs for later mutual recursion closure. The prefix proof itself constructs
lookup, actual POP, original arguments/environment and full child resources. -/
theorem compatible_runtime_apply_resolve_original_goal_pair_of_callee
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit childReserve symbol : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (calleeFirst : AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit childReserve
      function arguments environment result events)
    (calleeObserved : AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit childReserve
      function arguments environment result events) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events ∧
    AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events := by
  exact ⟨admitted_runtime_apply_resolve_original_first_goal_of_callee transport kind lookup calleeFirst,
    admitted_runtime_apply_resolve_observed_goal_of_callee transport kind lookup calleeObserved⟩

/-- Original RuntimeApplyResourceBudget.resolve constructor, including its
child budget and exact max16 reserve, supplies the full two original goals.
The uniform child proof duties are the original recursive induction hypotheses. -/
theorem compatible_runtime_apply_resource_resolve_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve symbol : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (childBudget : RuntimeApplyResourceBudget policy limit input function arguments environment output result events childReserve)
    (calleeFirst : AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit childReserve
      function arguments environment result events)
    (calleeObserved : AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit childReserve
      function arguments environment result events) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events ∧
    AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events := by
  exact compatible_runtime_apply_resolve_original_goal_pair_of_callee transport kind lookup calleeFirst calleeObserved

end SectorLisp.X86.FirmwareAdmittedResolveOriginalGoalsCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedResolveOriginalGoalsCurrentDraft.admitted_runtime_apply_resolve_original_first_goal_of_callee
#print axioms SectorLisp.X86.FirmwareAdmittedResolveOriginalGoalsCurrentDraft.compatible_runtime_apply_resolve_original_goal_pair_of_callee
#print axioms SectorLisp.X86.FirmwareAdmittedResolveOriginalGoalsCurrentDraft.compatible_runtime_apply_resource_resolve_original_goals
