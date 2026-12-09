import SectorLisp.X86.RuntimePureFirstReturnRefinement
import SectorLisp.X86.KeyboardContextTransportKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedPureObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE ONLY: original pure semantic derivations discharge the existing
observed post after forward erasure. No admitted existence is inferred. -/
theorem admitted_runtime_apply_pure_derivation_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol ≠ .resolve)
    (notRead : AssemblyLisp.builtinKind symbol ≠ .read)
    (notPrint : AssemblyLisp.builtinKind symbol ≠ .print)
    (allocation : AssemblyLisp.builtinKind symbol = .cons → input.eval.data.next+1 < 8192) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  intro before parent invariant initial count actual next actualEvents run
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    SectorLisp.X86.runtime_apply_pure_derivation_observed_goal
      derivation notResolve notRead notPrint allocation
      before parent invariant count actual next actualEvents
      (ContextualFirmwareDesignDraft.admitted_until_erases run)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    FirmwareAdmittedTransportDraft.admitted_until_compatible_new transport run initial⟩

/-- The same arbitrary admitted run supplies the original five-case count table. -/
theorem admitted_runtime_apply_pure_derivation_observed_count
    {Protected : Address → Prop}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol count : Nat}
    {before actual : State} {arguments environment result : Ptr}
    {events actualEvents : List BiosEvent} {after : BiosWorld}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol ≠ .resolve)
    (notRead : AssemblyLisp.builtinKind symbol ≠ .read)
    (notPrint : AssemblyLisp.builtinKind symbol ≠ .print)
    (allocation : AssemblyLisp.builtinKind symbol = .cons → input.eval.data.next+1 < 8192)
    (parent : RuntimeApplyEntry input before limit reserve (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (run : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat < (current.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    count = pureApplyInstructionCount symbol := by
  exact SectorLisp.X86.runtime_apply_pure_derivation_observed_count
    derivation notResolve notRead notPrint allocation parent invariant
    (ContextualFirmwareDesignDraft.admitted_until_erases run)

end SectorLisp.X86.FirmwareAdmittedPureObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPureObservedDraft.admitted_runtime_apply_pure_derivation_observed_goal
#print axioms SectorLisp.X86.FirmwareAdmittedPureObservedDraft.admitted_runtime_apply_pure_derivation_observed_count
