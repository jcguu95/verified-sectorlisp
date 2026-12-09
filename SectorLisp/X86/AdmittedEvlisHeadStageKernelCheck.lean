import SectorLisp.X86.AdmittedEvlisHeadPrefixKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.EvlisHeadBridge

namespace SectorLisp.X86.FirmwareAdmittedEvlisHeadStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies genuine parent55,
   original typed1482, child-until-to-parent-prefix26 and prefix append29.
   Uniform original Eval FirstReturn IH supplies the actual child trace/post.
   False TEST auxiliary is chosen only for this existence construction. -/
theorem admitted_evlis_cons_actual_head_return_stage
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {input middle : AssemblyConcrete.RuntimeEvalState} {before : State} {limit headReserve tailReserve : Nat}
    {items head tail environment value : Ptr} {firstEvents : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (headExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents) :
    ∃ headCount returned,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (5+headCount) before returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected
        (fun current => ((evlisPrep3 (evlisDispatch false before)).regs .sp).toNat<(current.regs .sp).toNat)
        headCount (evlisPrep3 (evlisDispatch false before)) returned input.eval.world middle.eval.world firstEvents ∧
      EvlisHeadReturnPost input.eval middle.eval (evlisDispatch false before) returned tail value ∧
      RuntimeSpareRep middle returned limit ∧ Compatible returned middle.eval.world ∧
      RuntimeEvalEntry input (evlisPrep3 (evlisDispatch false before)) limit headReserve head environment ∧
      EvlisHeadPre input.eval (evlisDispatch false before) (evlisPrep3 (evlisDispatch false before)) items head tail ∧
      RuntimeCallPre input (evlisDispatch false before) limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment := by
  obtain ⟨prefix5,call,setup,headSpare,childEntry,childNat,dispatchSp,childCompatible⟩ :=
    FirmwareAdmittedEvlisHeadPrefixDraft.admitted_runtime_evlis_nonempty_five_prefix
      transport false parent itemsCell nonNil initial
  obtain ⟨headCount,returned,next,actualEvents,childFirst,childPost,spare,eventSound,worldSound,cpu,bios,compatible⟩ :=
    headExists (evlisPrep3 (evlisDispatch false before)) childEntry invariant childCompatible
  rw [eventSound,worldSound] at childFirst
  rw [worldSound] at compatible
  have included : ∀ current : State, (before.regs .sp).toNat<(current.regs .sp).toNat →
      ((evlisPrep3 (evlisDispatch false before)).regs .sp).toNat<(current.regs .sp).toNat := by
    intro current crossed
    rw [childNat]
    omega
  have childPrefix := admitted_child_until_parent_prefix included childFirst
  have parentPrefix : AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (5+headCount) before returned input.eval.world middle.eval.world firstEvents := by
    simpa only [List.nil_append] using prefix5.append_prefix childPrefix
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  have dispatchIp := (FirmwareAdmittedEvlisHeadTypedDraft.runtime_evlis_nonempty_actual_head_setup
    false parent itemsCell nonNil).2.1
  have post := evlis_head_return_bridge setup childPost dispatchIp call.ss floor.1 call.room.upper
  exact ⟨headCount,returned,parentPrefix,childFirst,post,spare,compatible,childEntry,setup,call⟩

end SectorLisp.X86.FirmwareAdmittedEvlisHeadStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisHeadStageDraft.admitted_evlis_cons_actual_head_return_stage
