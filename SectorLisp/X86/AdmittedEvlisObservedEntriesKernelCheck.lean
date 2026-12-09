import SectorLisp.X86.AdmittedEvlisObservedPrefixesKernelCheck
import SectorLisp.X86.AdmittedEvlisHeadTypedKernelCheck
import SectorLisp.X86.AdmittedEvlisTailEntryKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisHeadObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Original parent bounds produce both prefixes;
the TEST auxiliary and callee suffix come from this same admitted run. -/
theorem runtime_evlis_nonempty_actual_observed_head_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit headReserve tailReserve count : Nat} {items head tail environment : Ptr}
    {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (initial : Compatible before input.eval.world)
    (run : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after events) :
    ∃ auxiliary remaining, count=5+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        5 before (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world input.eval.world [] ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (evlisPrep3 (evlisDispatch auxiliary before)) actual input.eval.world after events ∧
      EvlisHeadPre input.eval (evlisDispatch auxiliary before)
        (evlisPrep3 (evlisDispatch auxiliary before)) items head tail ∧
      RuntimeSpareRep input (evlisPrep3 (evlisDispatch auxiliary before)) limit ∧
      RuntimeEvalEntry input (evlisPrep3 (evlisDispatch auxiliary before)) limit headReserve head environment ∧
      RuntimeCallPre input (evlisDispatch auxiliary before) limit
        (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment ∧
      (evlisDispatch auxiliary before).ip=227 ∧
      ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
      Compatible (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world := by
  have nonzero : before.regs .di≠0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective parent.representation.runtime.evaluation.heap.capacity parent.argumentsBound
      (show PtrInHeap input.eval.data.next (.atom 0) from by change (0 : Nat)<32768; decide)
    rw [show (0 : Word)=BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using parent.argumentsWord.symm.trans zero
  obtain ⟨auxiliary,prepCount,dispatchCost,prefix2,tail2,dispatchCompatible,dispatchCode,dispatchIp,frame⟩ :=
    FirmwareAdmittedEvlisDispatchObservedDraft.admitted_evlis_non_nil_two_observed_suffix
      transport initial parent.code parent.entry nonzero (Nat.le_refl _) run
  obtain ⟨code,entry,call,setup,headRep,childEntry,childNat,dispatchSp⟩ :=
    FirmwareAdmittedEvlisHeadTypedDraft.runtime_evlis_nonempty_actual_head_setup
      auxiliary parent itemsCell nonNil
  have reserveBounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  have bounded : ((evlisDispatch auxiliary before).regs .sp).toNat≤(before.regs .sp).toNat := by
    simpa only [dispatchSp] using Nat.le_refl (before.regs .sp).toNat
  obtain ⟨remaining,prepCost,prefix3,last,headCompatible,heapRep,finalCode,finalIp,finalSp,returnWord,full,runtime⟩ :=
    FirmwareAdmittedEvlisPrepObservedDraft.admitted_evlis_prep_three_observed_suffix
      (ceiling := (before.regs .sp).toNat) transport dispatchCompatible
      call.representation.runtime.evaluation.heap code entry call.cs call.ss
      floor.1 call.room.upper bounded tail2
  have prefix5 : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat) 5
      before (evlisPrep3 (evlisDispatch auxiliary before)) input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using prefix2.append_prefix prefix3
  exact ⟨auxiliary,remaining,(by omega),prefix5,last,setup,headRep,childEntry,call,entry,childNat,headCompatible⟩

end SectorLisp.X86.FirmwareAdmittedEvlisHeadObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisHeadObservedDraft.runtime_evlis_nonempty_actual_observed_head_entry
namespace SectorLisp.X86.FirmwareAdmittedEvlisTailTypedObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. The head post and spare are produced by the
previous actual child-return stage. All tail bounds come from that post and
the original parent room; no second-child completion is a premise. -/
theorem runtime_evlis_original_observed_tail_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle : AssemblyConcrete.RuntimeEvalState} {before returned actual : State}
    {limit headReserve tailReserve count : Nat} {head tail environment value : Ptr}
    {headEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeCallPre input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value headEvents)
    (post : EvlisHeadReturnPost input.eval middle.eval before returned tail value)
    (rep : RuntimeSpareRep middle returned limit) (initial : Compatible returned middle.eval.world)
    (run : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count returned actual middle.eval.world after actualEvents) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        3 returned (evlisTailPrep3 returned) middle.eval.world middle.eval.world [] ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (evlisTailPrep3 returned) actual middle.eval.world after actualEvents ∧
      EvlisTailPre middle.eval returned (evlisTailPrep3 returned) tail value ∧
      RuntimeSpareRep middle (evlisTailPrep3 returned) limit ∧
      RuntimeEvlisEntry middle (evlisTailPrep3 returned) limit tailReserve tail environment ∧
      ((evlisTailPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-4 ∧
      Compatible (evlisTailPrep3 returned) middle.eval.world := by
  obtain ⟨setup,tailRep,childEntry,childNat,returnedNat,lower,upper,bounded⟩ :=
    FirmwareAdmittedEvlisTailEntryDraft.runtime_evlis_actual_tail_entry_resources parent headRun post rep
  have cs := (congrFun post.segments .cs).trans parent.cs
  have ss := (congrFun post.segments .ss).trans parent.ss
  obtain ⟨remaining,cost,actualPrefix,last,compatible,heapRep,code,entry,stack,returnWord,full,runtime⟩ :=
    FirmwareAdmittedEvlisTailObservedDraft.admitted_evlis_tail_three_observed_suffix
      (ceiling := (before.regs .sp).toNat) transport initial rep.runtime.evaluation.heap
      post.code post.entry cs ss lower upper bounded run
  exact ⟨remaining,cost,actualPrefix,last,setup,tailRep,childEntry,childNat,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTailTypedObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailTypedObservedDraft.runtime_evlis_original_observed_tail_entry
