import SectorLisp.X86.AdmittedEvlisNilStepsKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisNilPairDraft

/- NONIMPORT BODY: requires the actual four-CPU leaf and original runtime
observed provider; real imports are selected after sealing the leaf. -/
theorem compatible_runtime_evlis_nil_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat} {environment : Ptr} :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom 0) environment (.atom 0) [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  constructor
  · intro before parent invariant initial
    have actual := FirmwareAdmittedEvlisNilThinDraft.evlis_nil_four_admitted_first_return
      (Protected := Protected) parent
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      SectorLisp.X86.runtime_evlis_nil_observed_goal before parent invariant 4
        (evlisNil2 false before) semantic.eval.world []
        (ContextualFirmwareDesignDraft.admitted_until_erases actual)
    exact ⟨4,evlisNil2 false before,semantic.eval.world,[],actual,post,spare,
      eventSound,worldSound,cpu,bios,
      FirmwareAdmittedTransportDraft.admitted_until_compatible_new transport actual initial⟩
  · intro before parent invariant initial count actual next actualEvents run
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      SectorLisp.X86.runtime_evlis_nil_observed_goal before parent invariant count actual next actualEvents
        (ContextualFirmwareDesignDraft.admitted_until_erases run)
    exact ⟨post,spare,eventSound,worldSound,cpu,bios,
      FirmwareAdmittedTransportDraft.admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedEvlisNilPairDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisNilPairDraft.compatible_runtime_evlis_nil_original_goal_pair
