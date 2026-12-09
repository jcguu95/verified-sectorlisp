import SectorLisp.X86.AdmittedEvlisHeadStageKernelCheck
import SectorLisp.X86.AdmittedEvlisTailEntryKernelCheck
import SectorLisp.X86.AdmittedEvlisTailPrefixKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.RuntimeEvlisConsFirstReturnRefinement
import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86.FirmwareAdmittedEvlisTwoChildStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies head55, resource69,
   A91 actual tail-prefix, child26 and append29. Two original uniform IHs
   supply genuine children; this stage stops at return239 before Cons. -/
theorem admitted_evlis_cons_actual_two_child_return_stage
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {before : State} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (headExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents)
    (tailExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      middle final limit tailReserve tail environment tailValues secondEvents) :
    ∃ headCount tailCount headReturned tailReturned,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (8+headCount+tailCount) before tailReturned input.eval.world final.eval.world (firstEvents++secondEvents) ∧
      EvlisHeadReturnPost input.eval middle.eval (evlisDispatch false before) headReturned tail value ∧
      EvlisRemainderReturnPost middle.eval final.eval headReturned tailReturned value tailValues ∧
      RuntimeSpareRep final tailReturned limit ∧ Compatible tailReturned final.eval.world ∧
      RuntimeCallPre input (evlisDispatch false before) limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment := by
  obtain ⟨headCount,headReturned,headPrefix,headFirst,headPost,headRep,headCompatible,headEntry,headSetup,call⟩ :=
    FirmwareAdmittedEvlisHeadStageDraft.admitted_evlis_cons_actual_head_return_stage
      transport parent invariant initial itemsCell nonNil headExists
  obtain ⟨tailSetup,tailRep,tailEntry,tailNat,returnedNat,headLower,headUpper,peakBound⟩ :=
    FirmwareAdmittedEvlisTailEntryDraft.runtime_evlis_actual_tail_entry_resources call headRun headPost headRep
  have dispatchSp := congrFun (evlis_dispatch_frame false before).registers .sp
  have returnedCs := (congrFun headPost.segments .cs).trans call.cs
  have returnedSs := (congrFun headPost.segments .ss).trans call.ss
  have originalPeak : (headReturned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    simpa only [dispatchSp] using peakBound
  obtain ⟨tailPrefix,tailFull,tailRuntime,tailHeap,tailCode,tailIp,tailSp,tailWord⟩ :=
    FirmwareAdmittedEvlisTailPrefixDraft.admitted_evlis_tail_three_prefix
      (Protected := Protected) (ceiling := (before.regs .sp).toNat) middle.eval.world
      headRep.runtime.evaluation.heap headPost.code headPost.entry returnedCs returnedSs
      headLower headUpper originalPeak
  have tailCompatible := AdmittedBiosPrefix.compatible transport tailPrefix headCompatible
  have middleInvariant := runtime_evlis_head_semantic_invariant parent invariant itemsCell headRun
  obtain ⟨tailCount,tailReturned,next,actualEvents,tailFirst,tailPost,finalRep,eventSound,worldSound,cpu,bios,compatible⟩ :=
    tailExists (evlisTailPrep3 headReturned) tailEntry middleInvariant tailCompatible
  rw [eventSound,worldSound] at tailFirst
  rw [worldSound] at compatible
  have included : ∀ current : State, (before.regs .sp).toNat<(current.regs .sp).toNat →
      ((evlisTailPrep3 headReturned).regs .sp).toNat<(current.regs .sp).toNat := by
    intro current crossed
    rw [tailNat,dispatchSp]
    omega
  have childPrefix := admitted_child_until_parent_prefix included tailFirst
  have tailWhole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (3+tailCount) headReturned tailReturned middle.eval.world final.eval.world secondEvents := by
    simpa only [List.nil_append] using tailPrefix.append_prefix childPrefix
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (8+headCount+tailCount) before tailReturned input.eval.world final.eval.world (firstEvents++secondEvents) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using headPrefix.append_prefix tailWhole
  have remainder := evlis_remainder_return_bridge tailSetup tailPost headPost.entry returnedSs headLower headUpper
  exact ⟨headCount,tailCount,headReturned,tailReturned,whole,headPost,remainder,finalRep,compatible,call⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTwoChildStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTwoChildStageDraft.admitted_evlis_cons_actual_two_child_return_stage
