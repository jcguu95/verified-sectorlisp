import SectorLisp.X86.AdmittedEvlisObservedEntriesKernelCheck
import SectorLisp.X86.AdmittedEvlisTailEntryKernelCheck
import SectorLisp.X86.AdmittedSpCutKernelCheck
import SectorLisp.X86.EvlisHeadBridge
import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86.FirmwareAdmittedEvlisObservedHeadReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
  FirmwareAdmittedSpCutDraft

/- NONIMPORT / SOURCE_ONLY. The original uniform child Observed IH is an
induction premise. The child's actual first boundary cuts this same SAME run. -/
theorem admitted_evlis_original_observed_head_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input middle : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit headReserve tailReserve count : Nat} {items head tail environment value : Ptr}
    {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (headIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents)
    (run : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ auxiliary headCount remaining returned tailEvents,
      count=5+headCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      AdmittedBiosUntil Protected
        (fun current => ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat<(current.regs .sp).toNat)
        headCount (evlisPrep3 (evlisDispatch auxiliary before)) returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        headCount (evlisPrep3 (evlisDispatch auxiliary before)) returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvlisHeadReturnPost input.eval middle.eval (evlisDispatch auxiliary before) returned tail value ∧
      RuntimeSpareRep middle returned limit ∧ Compatible returned middle.eval.world ∧
      RuntimeCallPre input (evlisDispatch auxiliary before) limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment ∧
      (evlisDispatch auxiliary before).ip=227 := by
  obtain ⟨auxiliary,prepCount,prepCost,prefix5,prepTail,setup,headRep,childEntry,call,dispatchIp,childNat,childCompatible⟩ :=
    FirmwareAdmittedEvlisHeadObservedDraft.runtime_evlis_nonempty_actual_observed_head_entry
      transport parent itemsCell nonNil initial run
  have ceilings : ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [childNat]
    omega
  obtain ⟨headCount,remaining,returned,next,firstActualEvents,tailEvents,
      cost,eventOrder,first,guarded,last,cutCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport childCompatible prepTail
  obtain ⟨callee,rep,eventSound,worldSound,cpu,bios,compatible⟩ := headIH
    (evlisPrep3 (evlisDispatch auxiliary before)) childEntry invariant childCompatible
    headCount returned next firstActualEvents first
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last compatible
  rw [eventSound] at eventOrder
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  have post := evlis_head_return_bridge setup callee dispatchIp call.ss floor.1 call.room.upper
  exact ⟨auxiliary,headCount,remaining,returned,tailEvents,by omega,eventOrder,
    first,guarded,last,post,rep,compatible,call,dispatchIp⟩

end SectorLisp.X86.FirmwareAdmittedEvlisObservedHeadReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisObservedHeadReturnDraft.admitted_evlis_original_observed_head_return
namespace SectorLisp.X86.FirmwareAdmittedEvlisObservedTailReturnDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
  FirmwareAdmittedSpCutDraft

/- NONIMPORT / SOURCE_ONLY. Original tail Observed IH is applied to the
actual same-run child boundary. The head stage provides its post and spare. -/
theorem admitted_evlis_original_observed_tail_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {before returned actual : State}
    {limit headReserve tailReserve count : Nat} {head tail environment value tailValues : Ptr}
    {firstEvents secondEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeCallPre input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (headPost : EvlisHeadReturnPost input.eval middle.eval before returned tail value)
    (headRep : RuntimeSpareRep middle returned limit) (invariant : RuntimeRecursiveInvariant middle)
    (initial : Compatible returned middle.eval.world)
    (tailIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      middle final limit tailReserve tail environment tailValues secondEvents)
    (run : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count returned actual middle.eval.world after actualEvents) :
    ∃ tailCount remaining tailReturned consEvents,
      count=3+tailCount+remaining ∧ actualEvents=secondEvents++consEvents ∧
      AdmittedBiosUntil Protected
        (fun current => ((evlisTailPrep3 returned).regs .sp).toNat<(current.regs .sp).toNat)
        tailCount (evlisTailPrep3 returned) tailReturned middle.eval.world final.eval.world secondEvents ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        tailCount (evlisTailPrep3 returned) tailReturned middle.eval.world final.eval.world secondEvents ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining tailReturned actual final.eval.world after consEvents ∧
      EvlisRemainderReturnPost middle.eval final.eval returned tailReturned value tailValues ∧
      RuntimeSpareRep final tailReturned limit ∧ Compatible tailReturned final.eval.world := by
  obtain ⟨prepCount,prepCost,prefix3,prepTail,setup,tailRep,childEntry,childNat,childCompatible⟩ :=
    FirmwareAdmittedEvlisTailTypedObservedDraft.runtime_evlis_original_observed_tail_entry
      transport parent headRun headPost headRep initial run
  have ceilings : ((evlisTailPrep3 returned).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [childNat]
    omega
  obtain ⟨tailCount,remaining,tailReturned,next,secondActualEvents,consEvents,
      cost,eventOrder,first,guarded,last,cutCompatible⟩ :=
    admitted_first_sp_cut_compatible ceilings transport childCompatible prepTail
  obtain ⟨callee,rep,eventSound,worldSound,cpu,bios,compatible⟩ := tailIH
    (evlisTailPrep3 returned) childEntry invariant childCompatible tailCount tailReturned next secondActualEvents first
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last compatible
  rw [eventSound] at eventOrder
  obtain ⟨tailSetup,tailSpare,entry,calledNat,returnedNat,lower,upper,bounded⟩ :=
    FirmwareAdmittedEvlisTailEntryDraft.runtime_evlis_actual_tail_entry_resources parent headRun headPost headRep
  have ss := (congrFun headPost.segments .ss).trans parent.ss
  have post := evlis_remainder_return_bridge setup callee headPost.entry ss lower upper
  exact ⟨tailCount,remaining,tailReturned,consEvents,by omega,eventOrder,
    first,guarded,last,post,rep,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvlisObservedTailReturnDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisObservedTailReturnDraft.admitted_evlis_original_observed_tail_return
