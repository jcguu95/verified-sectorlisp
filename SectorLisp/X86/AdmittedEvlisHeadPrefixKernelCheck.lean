import SectorLisp.X86.AdmittedEvlisDispatchKernelCheck
import SectorLisp.X86.AdmittedEvlisPrepPrefixKernelCheck
import SectorLisp.X86.AdmittedEvlisHeadTypedKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisHeadPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies dispatch61, setup74,
   original typed1482 and the actual same-halt prefix append29 components.
   This ends at the typed Eval409 entry; no child IH or execution is supplied. -/
theorem admitted_runtime_evlis_nonempty_five_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {limit headReserve tailReserve : Nat}
    {items head tail environment : Ptr} (auxiliary : Bool)
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (initial : Compatible before input.eval.world) :
    AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      5 before (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world input.eval.world [] ∧
    RuntimeCallPre input (evlisDispatch auxiliary before) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment ∧
    EvlisHeadPre input.eval (evlisDispatch auxiliary before)
      (evlisPrep3 (evlisDispatch auxiliary before)) items head tail ∧
    RuntimeSpareRep input (evlisPrep3 (evlisDispatch auxiliary before)) limit ∧
    RuntimeEvalEntry input (evlisPrep3 (evlisDispatch auxiliary before)) limit headReserve head environment ∧
    ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
    (evlisDispatch auxiliary before).regs .sp=before.regs .sp ∧
    Compatible (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world := by
  obtain ⟨dispatchCode,dispatchIp,call,headPost,headSpare,headEntry,childSp,dispatchSp⟩ :=
    FirmwareAdmittedEvlisHeadTypedDraft.runtime_evlis_nonempty_actual_head_setup
      auxiliary parent itemsCell nonNil
  have nonzero : before.regs .di≠0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective parent.representation.runtime.evaluation.heap.capacity parent.argumentsBound
      (show PtrInHeap input.eval.data.next (.atom 0) from by change (0 : Nat)<32768; decide)
    rw [show (0 : Word)=BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using parent.argumentsWord.symm.trans zero
  have dispatch := FirmwareAdmittedEvlisDispatchPrefixDraft.admitted_evlis_non_nil_two_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat) input.eval.world auxiliary
    parent.code parent.entry nonzero (Nat.le_refl _)
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  have setup := FirmwareAdmittedEvlisPrepPrefixDraft.admitted_evlis_prep_three_prefix
    (Protected := Protected) (ceiling := (before.regs .sp).toNat) input.eval.world
    call.representation.runtime.evaluation.heap dispatchCode dispatchIp call.cs call.ss floor.1 call.room.upper
    (by rw [dispatchSp]; exact Nat.le_refl _)
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      5 before (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using dispatch.1.append_prefix setup.1
  exact ⟨actualPrefix,call,headPost,headSpare,headEntry,childSp,dispatchSp,
    AdmittedBiosPrefix.compatible transport actualPrefix initial⟩

end SectorLisp.X86.FirmwareAdmittedEvlisHeadPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisHeadPrefixDraft.admitted_runtime_evlis_nonempty_five_prefix
