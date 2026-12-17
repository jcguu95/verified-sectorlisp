import SectorLisp.X86.ApplyResolveObservedDispatch
import SectorLisp.X86.ResolveObservedAssocEntry
import SectorLisp.X86.ResolveReturn
import SectorLisp.X86.AssocSemanticObservedFirstReturn
import SectorLisp.X86.BiosExecutionUntilCut

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem resolve_observed_cancel (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The derived actual Assoc post and genuine POP SI supply a resolved Apply
entry. The original argument word comes from the real saved slot; caller
words survive the actual stores and readonly lookup. No recursive Apply
post or desired restored arguments are assumed. -/
theorem resolve_observed_return_bridge {semantic : AssemblyLisp.EvalState}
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

/-- Arbitrary actual named-function Apply first return derives its own
dispatch, real PUSH/CALL Assoc entry, first lookup return and POP SI. Finite
Assoc semantics supplies the actual miss count, full spare and saved arguments.
The resulting uniform Apply entry has the original SP/environment/arguments
and the looked-up function. Same original outer remainder/world/events are
retained; no recursive callee completion/count/endpoint is an input. -/
theorem runtime_apply_resolve_observed_entry {semantic : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit childReserve symbol count : Nat}
    {arguments environment function : Ptr} {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment function)
    (observed : BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual semantic.eval.world after events) :
    ∃ misses remaining child,
      AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment function misses ∧
      count=4*misses+15+remaining ∧
      BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining child actual semantic.eval.world after events ∧
      ResolvedApplyEntry semantic.eval before child function ∧
      RuntimeApplyEntry semantic child limit childReserve function arguments environment := by
  have excluded : ∀ machine : State, (machine.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(machine.regs .sp).toNat := by
    intro machine below crossed
    omega
  obtain ⟨assocPrefixCount,dispatchCost,dispatchTail,dispatchPost,dispatchParent,dispatchIp⟩ :=
    runtime_apply_resolve_observed_dispatch parent kind (Nat.le_refl _) excluded observed
  have dispatchFrame := apply_resolve_prefix_frame before false
  have dispatchSp := congrFun dispatchFrame.registers .sp
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans parent.functionWord
  have argumentsWord := (congrFun dispatchFrame.registers .si).trans parent.argumentsWord
  have minimum : 16≤max 16 childReserve := Nat.le_max_left _ _
  have covered : 4≤max 16 childReserve := by omega
  obtain ⟨assocSuffixCount,setupCost,assocSuffix,setup,calledParent⟩ := runtime_resolve_observed_assoc_entry
    (ceiling := (before.regs .sp).toNat) dispatchParent dispatchIp covered dispatchWord parent.functionBound
      argumentsWord parent.argumentsBound (by simpa only [dispatchSp] using (Nat.le_refl (before.regs .sp).toNat))
      excluded dispatchTail
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 4) covered
  have firstNat : ((applyResolvePrefix false before).regs .sp-2).toNat=
      ((applyResolvePrefix false before).regs .sp).toNat-2 :=
    word_decrement_toNat ((applyResolvePrefix false before).regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : ((applyResolvePrefix false before).regs .sp-2-2).toNat=
      ((applyResolvePrefix false before).regs .sp-2).toNat-2 :=
    word_decrement_toNat ((applyResolvePrefix false before).regs .sp-2) 2
      (by rw [firstNat]; have lower := floor.1; omega)
  have calledNat : ((resolveCall (applyResolvePrefix false before)).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat,dispatchSp]
    omega
  have endpoint : ((resolveCall (applyResolvePrefix false before)).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨assocCount,restoreCount,returned,next,prefixEvents,tailEvents,cutCost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut (cut := fun machine => ((resolveCall (applyResolvePrefix false before)).regs .sp).toNat<
      (machine.regs .sp).toNat) assocSuffix endpoint
  obtain ⟨misses,counted,assocCost,assocPost,returnedRep,worldSame,eventsSame,assocCpu,assocBios⟩ :=
    runtime_assoc_semantic_observed_first_return lookup calledParent.representation calledParent.code setup.ip
      setup.keyBound setup.keyWord setup.environmentWord calledParent.bx
      (calledParent.es.trans calledParent.representation.runtime.evaluation.heap.ds.symm)
      calledParent.direction calledParent.cs calledParent.ss (by simpa using calledParent.room.lower)
      calledParent.room.upper first
  rw [worldSame] at last
  rw [eventsSame,List.nil_append] at eventOrder
  rw [←eventOrder] at last
  have returnedIp : returned.ip=333 := assocPost.returned.trans setup.returnWord
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [assocPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    rw [calledNat]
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
  obtain ⟨remaining,popCost,tail⟩ := bios_until_full_cpu_head pop
    (excluded returned (by rw [returnedNat]; omega)) last
  have restoredFrame := resolve_restore_frame returned
  have rep := runtime_spare_readonly_rep returnedRep (resolve_restore_eval_memory returnedRep.runtime.evaluation)
    restoredFrame.memory restoredFrame.segments
  have localPost := resolve_observed_return_bridge setup assocPost argumentsWord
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
  exact ⟨misses,remaining,resolveReturnRestore returned,counted,by omega,tail,resolved,child⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_observed_return_bridge
#print axioms SectorLisp.X86.runtime_apply_resolve_observed_entry
