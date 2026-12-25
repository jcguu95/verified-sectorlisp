import SectorLisp.X86.RuntimeResolveObservedEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem resolve_prefix_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

/-- The four actual decoded TEST/JNS/CMP/JA instructions have a finite
CPU-only execution to resolve329. False AF chooses an existence witness;
the observed theorem separately covers every admitted AF choice. -/
theorem runtime_apply_resolve_dispatch_bios {semantic : AssemblyLisp.EvalState}
    {before : State} {symbol : Nat}
    (rep : EvalMemoryRep semantic before) (word : before.regs .ax=encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (bounded : symbol<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) :
    BiosExecution 4 before (applyResolvePrefix false before) semantic.world semantic.world [] := by
  have testCode : RuntimeCodeLoaded (applyTest false before) := code
  have dispatch : RuntimeCore.Steps 2 before (applyDispatch false before) :=
    .succ ⟨false,apply_dispatch_site_step code .test entry false⟩
      (.succ ⟨false,apply_dispatch_site_step testCode .branch (apply_test_ip false entry) false⟩ (.zero _))
  have frame := apply_dispatch_frame false before
  have dispatchCode := (apply_dispatch_tail_frame rep code false).code
  have dispatchWord := (congrFun frame.registers .ax).trans word
  have dispatchIp := apply_atom_dispatch_ip word bounded entry false
  have ips := resolve_builtin_dispatch_ips dispatchWord
    ((AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind) bounded dispatchIp
  have compareFrame : (builtinHeader1 (applyDispatch false before)).memory=
        (applyDispatch false before).memory ∧
      (builtinHeader1 (applyDispatch false before)).segments=(applyDispatch false before).segments := by
    simpa only [builtinHeader1,builtinSiteLength] using
      builtin_site_memory_frame .limit false (applyDispatch false before)
  have compareCode : RuntimeCodeLoaded (builtinHeader1 (applyDispatch false before)) := by
    intro index inside
    simpa only [compareFrame.1,compareFrame.2] using dispatchCode index inside
  have high : RuntimeCore.Steps 2 (applyDispatch false before) (applyResolvePrefix false before) :=
    .succ ⟨false,builtin_site_step dispatchCode .limit dispatchIp false⟩
      (.succ ⟨false,builtin_site_step compareCode .resolve ips.1 false⟩ (.zero _))
  exact bios_execution_base_steps (resolve_prefix_runtime_append dispatch high) semantic.world

/-- Finite semantic lookup constructs the actual resolver execution and a
full uniform resolved Apply entry, without a supplied successful machine
trace, child endpoint or child count. Real PUSH/CALL stores preserve spare
RAM; counted Assoc and real POP restore the original arguments and SP.
The prefix is silent and costs exactly four instructions per missed binding
plus fifteen. Recursive Apply has not executed at this point. -/
theorem runtime_apply_resolve_prefix_bios {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : State} {limit childReserve symbol : Nat} {arguments environment function : Ptr}
    (parent : RuntimeApplyEntry semantic before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment function) :
    ∃ misses child,
      AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment function misses ∧
      BiosExecution (4*misses+15) before child semantic.eval.world semantic.eval.world [] ∧
      ResolvedApplyEntry semantic.eval before child function ∧
      RuntimeApplyEntry semantic child limit childReserve function arguments environment := by
  have dispatch := runtime_apply_resolve_dispatch_bios parent.representation.runtime.evaluation
    parent.functionWord kind parent.functionBound parent.code parent.entry
  have dispatchProof := apply_resolve_prefix_execution parent.representation.runtime.evaluation
    parent.functionWord kind parent.functionBound parent.code parent.entry
  have dispatchPost := dispatchProof.2.2.1
  have dispatchFrame := apply_resolve_prefix_frame before false
  have dispatchRep := runtime_spare_readonly_rep parent.representation dispatchPost.representation
    dispatchFrame.memory dispatchFrame.segments
  have dispatchStack : (applyResolvePrefix false before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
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
  have call := resolve_call_execution dispatchRep.runtime.evaluation.heap dispatchParent.code
    dispatchProof.2.1 dispatchParent.cs dispatchParent.ss floor.1 dispatchParent.room.upper
  have setup := (resolve_assoc_entry_execution dispatchRep.runtime.evaluation keyWord parent.functionBound
    argumentWord parent.argumentsBound dispatchParent.environmentWord dispatchParent.code dispatchProof.2.1
    dispatchParent.cs dispatchParent.ss floor.1 dispatchParent.room.upper floor.2.2).2.1
  have lowerFrame := resolve_call_runtime_lower_frame dispatchProof.2.1
    dispatchParent.representation.runtime.evaluation.heap.ds dispatchParent.ss floor.1
    dispatchParent.room.upper dispatchParent.representation.spare.bounded floor.2.1
  have calledRep := runtime_lower_frame_rep (output := semantic) dispatchRep setup.representation rfl rfl lowerFrame
  have calledStack : (resolveCall (applyResolvePrefix false before)).regs .sp=
      (applyResolvePrefix false before).regs .sp-BitVec.ofNat 16 4 := by
    rw [setup.stack]
    apply BitVec.eq_of_toNat_eq
    have bound := ((applyResolvePrefix false before).regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  have calledRoom := runtime_stack_room_child (output := semantic) (offset := 4) (childReserve := 0)
    dispatchParent.room (by simpa using covered) calledStack rfl
  have calledFrame := resolve_call_registers (applyResolvePrefix false before)
  have calledParent := runtime_call_pre_control_frame dispatchParent calledRep calledRoom setup.code
    setup.segments setup.bx setup.direction (calledFrame.2.1 .dx (by decide))
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics lookup
  obtain ⟨returned,assocTrace,assocPost⟩ := assoc_count_refines counted calledRep.runtime.evaluation.heap
    calledParent.code setup.ip setup.keyBound setup.keyWord setup.environmentWord calledParent.bx
    (calledParent.es.trans calledParent.representation.runtime.evaluation.heap.ds.symm)
    calledParent.direction calledParent.cs calledParent.ss (by simpa using calledParent.room.lower)
    calledParent.room.upper
  have returnedRep := runtime_spare_readonly_rep calledRep (eval_memory_assoc setup.representation assocPost)
    assocPost.memory assocPost.segments
  have returnedCode : RuntimeCodeLoaded returned := by
    intro index inside
    simpa only [assocPost.memory,assocPost.segments] using setup.code index inside
  have returnedIp : returned.ip=333 := assocPost.returned.trans setup.returnWord
  have pop : FullCore.step returned=some (resolveReturnRestore returned) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si)) (length := 1)
      returnedCode 333 1 returnedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have popTrace : FullCore.Steps 1 returned (resolveReturnRestore returned) := .succ pop (.zero _)
  have restoreFrame := resolve_restore_frame returned
  have rep := runtime_spare_readonly_rep returnedRep (resolve_restore_eval_memory returnedRep.runtime.evaluation)
    restoreFrame.memory restoreFrame.segments
  have localPost := resolve_observed_return_bridge setup assocPost argumentWord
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
  have callBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift call.1)) semantic.eval.world
  have assocBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift assocTrace)) semantic.eval.world
  have popBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift popTrace)) semantic.eval.world
  have execution := bios_execution_append (bios_execution_append (bios_execution_append dispatch callBios) assocBios) popBios
  have cost : ((4+2)+(4*misses+8))+1=4*misses+15 := by omega
  refine ⟨misses,resolveReturnRestore returned,counted,?_,resolved,child⟩
  simpa only [cost,List.nil_append] using execution

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_resolve_dispatch_bios
#print axioms SectorLisp.X86.runtime_apply_resolve_prefix_bios
