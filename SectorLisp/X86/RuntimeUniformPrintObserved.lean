import SectorLisp.X86.RuntimeUniformIoBios
import SectorLisp.X86.ApplyRuntimePrintSpareObserved

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The uniform Apply entry derives the whole PRINT context and every
actual stack/atomic/spare condition. The semantic certificate and one actual
first-return trace suffice for full runtime/caller/events/world preservation;
no new successful-machine or child resource assumption is added. -/
theorem apply_uniform_runtime_print_observed_first_return (firmware : PrintFirmwareAssumptions)
    {readerContext : AssemblyReader.ReaderContext} {semantic output : RuntimeEvalState}
    {before out : State} {limit allowance reserve count : Nat}
    {arguments first rest environment result : Ptr} {events actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeApplyEntry semantic before limit allowance (.atom 28) arguments environment)
    (certificate : PrintEffectStack ⟨0,2⟩ semantic arguments first environment output result events reserve)
    (fits : reserve≤allowance) (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.eval.world after actualEvents) :
    ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
    actualEvents=events ∧ after=output.eval.world ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out semantic.eval.world after actualEvents ∧
    (∃ registers requests, events=requests.map BiosEvent.teletype ∧
      PrintArgumentsReturnPost ⟨0,2⟩ reserve registers requests before out semantic.eval.world after) ∧
    AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment output result events := by
  have spare := parent.room.spare
  have floor : limit<(before.regs .sp).toNat-allowance := by omega
  obtain ⟨post,rep,eventSound,worldEq,cpu,bios,frame⟩ :=
    apply_runtime_print_spare_observed_first_return firmware certificate fits fetched parent.argumentsBound
      parent.representation parent.code parent.cs parent.ss parent.direction parent.bx
      (runtime_call_print_context parent.toRuntimeCallPre) parent.room.lower parent.room.upper floor parent.room.atomic
      (by
        have encoded : before.regs .ax=BitVec.ofNat 16 28 := by simpa only [encodePtr] using parent.functionWord
        exact encoded.trans (by decide)) parent.argumentsWord parent.environmentWord parent.entry observed
  exact ⟨post,rep,eventSound,worldEq,cpu,bios,frame,
    AssemblyConcrete.Apply.print (by decide) fetched (print_effect_stack_erases certificate)⟩

/-- The uniform PRINT branch has a real first return and EVERY actual first
return satisfies its precise concrete Lisp effect and complete runtime/spare
representation. Context, stack and segment facts come from the same input;
finite availability and firmware preservation remain independent obligations. -/
theorem apply_uniform_runtime_print_first_return_refines (firmware : PrintObservedFirmwareEnvironment)
    {readerContext : AssemblyReader.ReaderContext} {semantic output : RuntimeEvalState}
    {before : State} {limit allowance reserve : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit allowance (.atom 28) arguments environment)
    (certificate : PrintEffectStack ⟨0,2⟩ semantic arguments first environment output result events reserve)
    (fits : reserve≤allowance) (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    ∃ count out,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out semantic.eval.world output.eval.world events ∧
      AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment output result events ∧
      (∀ actualCount actual next actualEvents,
        BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
          actualCount before actual semantic.eval.world next actualEvents →
        ApplyProcedurePost semantic.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
        actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps actualCount before actual ∧
        BiosExecution actualCount before actual semantic.eval.world next actualEvents ∧
        (∃ registers requests, events=requests.map BiosEvent.teletype ∧
          PrintArgumentsReturnPost ⟨0,2⟩ reserve registers requests before actual semantic.eval.world next) ∧
        AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment output result events) := by
  have spare := parent.room.spare
  have floor : limit<(before.regs .sp).toNat-allowance := by omega
  obtain ⟨count,out,first,post,rep,cpu,bios,backward⟩ :=
    apply_runtime_print_spare_first_return_refines firmware certificate fits fetched parent.argumentsBound
      parent.representation parent.code parent.cs parent.ss parent.direction parent.bx
      (runtime_call_print_context parent.toRuntimeCallPre) parent.room.lower parent.room.upper floor parent.room.atomic
      (by
        have encoded : before.regs .ax=BitVec.ofNat 16 28 := by simpa only [encodePtr] using parent.functionWord
        exact encoded.trans (by decide)) parent.argumentsWord parent.environmentWord parent.entry
  have meaning : AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment
      output result events :=
    AssemblyConcrete.Apply.print (by decide) fetched (print_effect_stack_erases certificate)
  refine ⟨count,out,first,post,rep,cpu,bios,meaning,?_⟩
  intro actualCount actual next actualEvents observed
  exact apply_uniform_runtime_print_observed_first_return firmware.preservation parent certificate fits fetched observed

/-- The exact max16 PRINT policy allowance in the mutual evaluator budget
covers the certificate reserve. Its observed machine leaf needs only the
uniform parent and semantic fitting condition, with no recursive machine IH. -/
theorem apply_uniform_runtime_print_stack_fits_observed_first_return (firmware : PrintFirmwareAssumptions)
    {policy : StackPolicy} {readerContext : AssemblyReader.ReaderContext} {semantic output : RuntimeEvalState}
    {before out : State} {limit count : Nat} {arguments first rest environment result : Ptr}
    {events actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeApplyEntry semantic before limit (max 16 (policy.printReserve semantic arguments))
      (.atom 28) arguments environment)
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out semantic.eval.world after actualEvents) :
    ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
    actualEvents=events ∧ after=output.eval.world ∧ ArchitectureCore.Steps count before out ∧
    BiosExecution count before out semantic.eval.world after actualEvents ∧
    AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment output result events := by
  obtain ⟨reserve,certificate,bounded⟩ := fits
  obtain ⟨post,rep,eventSound,worldEq,cpu,bios,frame,meaning⟩ :=
    apply_uniform_runtime_print_observed_first_return firmware parent certificate
      (Nat.le_trans bounded (Nat.le_max_right _ _)) fetched observed
  exact ⟨post,rep,eventSound,worldEq,cpu,bios,meaning⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_uniform_runtime_print_observed_first_return
#print axioms SectorLisp.X86.apply_uniform_runtime_print_first_return_refines
#print axioms SectorLisp.X86.apply_uniform_runtime_print_stack_fits_observed_first_return
