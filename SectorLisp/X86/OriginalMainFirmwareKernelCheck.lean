import SectorLisp.X86.AdmittedCompleteOriginalKernelCheck
import SectorLisp.X86.OriginalFirmwareTransportKernelCheck

namespace SectorLisp.X86.FixedBinaryConcreteFirmware
open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareOriginalTransport FirmwareKeyboardProtectedMemory FixedBinaryResourceCorrectnessCurrentDraft

/-- The resource-bounded original theorem with constructed keyboard/PRINT
availability and transport. Initial physical compatibility, exact machine
representation, recursive invariant and finite resource budget remain explicit.
The existing IRET-only PRINT profile is not a physical display BIOS claim. -/
theorem fixed_binary_eval_from_initial_state
    {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {before : State}
    {expression environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeEvalResourceBudget policy limit input expression environment output result events reserve)
    (entry : RuntimeEvalEntry input before limit reserve expression environment)
    (invariant : RuntimeRecursiveInvariant input)
    (initial : OriginalCompatible before input.eval.world) :
    FixedInterpreterCodeAtEntry before ∧
    ∃ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      AdmittedBiosUntil SafePoint (fun st => (before.regs .sp).toNat < (st.regs .sp).toNat)
        count before actual input.eval.world next actualEvents ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents = events ∧ next = output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents ∧ OriginalCompatible actual next ∧
      AssemblyLisp.CarFirst.Eval (projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval expression environment output.eval result actualEvents := by
  exact FixedBinaryResourceCorrectnessCurrentDraft.fixed_binary_eval_from_initial_state
    original_transport original_keyboard_availability original_teletype_availability budget entry invariant initial

theorem fixed_binary_eval_every_actual_first_return
    {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {before : State}
    {expression environment result : Ptr} {events actualEvents : List BiosEvent}
    {count : Nat} {actual : State} {next : BiosWorld}
    (budget : RuntimeEvalResourceBudget policy limit input expression environment output result events reserve)
    (entry : RuntimeEvalEntry input before limit reserve expression environment)
    (invariant : RuntimeRecursiveInvariant input)
    (initial : OriginalCompatible before input.eval.world)
    (run : AdmittedBiosUntil SafePoint (fun st => (before.regs .sp).toNat < (st.regs .sp).toNat)
      count before actual input.eval.world next actualEvents) :
    FixedInterpreterCodeAtEntry before ∧
    EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
    actualEvents = events ∧ next = output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
    BiosExecution count before actual input.eval.world next actualEvents ∧ OriginalCompatible actual next ∧
    AssemblyLisp.CarFirst.Eval (projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval expression environment output.eval result actualEvents := by
  exact FixedBinaryResourceCorrectnessCurrentDraft.fixed_binary_eval_every_actual_first_return
    original_transport original_keyboard_availability original_teletype_availability budget entry invariant initial run

end SectorLisp.X86.FixedBinaryConcreteFirmware
#print axioms SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state
#print axioms SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_every_actual_first_return
