import SectorLisp.X86.ReaderOpeningObservedRefinement
import SectorLisp.X86.ReaderStrictListPrefix

namespace SectorLisp.X86

open AssemblyConcrete


/-- The real GetList288 closing branch discharges the full common strict
observed-return motive. Original finite whole resources derive all scanner
and scratch separation inputs. The same arbitrary observation supplies the
NIL post, final spare suffix, exact BIOS effects and both execution erasures.
The sole machine environment assumption is the independent scanner firmware
contract; no recursive list IH or endpoint/child completion is supplied. -/
theorem reader_list_nil_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult} {limit budget : Nat}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (closing : result.token=[41]) (allowance : AssemblyReader.localStackAllowance≤budget) :
    ReaderListObservedGoal reader (AssemblyReader.scanState readerMachineContext reader result)
      limit budget (.atom 0) (AssemblyReader.scanEvents readerMachineContext reader result) := by
  intro before world whole spare pre count actual next actualEvents original
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  change 16≤budget at allowance
  have resources := AssemblyReader.reader_budget_scan_resources
    (reader := reader) (output := AssemblyReader.scanState readerMachineContext reader result)
    (by change reader.eval.data.next≤reader.eval.data.next; exact Nat.le_refl _)
    (by change reader.finish≤reader.finish; exact Nat.le_refl _)
    whole.resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  have separate : limit<(before.regs .sp).toNat-10 := by
    have floor := whole.names.limitFloor
    omega
  have boundary := reader_caller_boundary_strict resources.upper
  obtain ⟨represented,post,finalSpare,eventSound⟩ := get_list_nil_boundary_reader_backward
    boundary (firmware.assumptions reader) pre.representation pre.code pre.entry room pre.forward
      pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero
      spare separate observedScan closing original
  have representedExact : AssemblyReaderRep (AssemblyReader.scanState readerMachineContext reader result) actual next := by
    simpa only [context] using represented
  have readerPost := reader_procedure_post_of_strong (reader_empty_return_post representedExact post)
  have spareExact : ReaderSpareBytes actual (AssemblyReader.scanState readerMachineContext reader result).finish limit :=
    finalSpare
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result := by
    simpa only [context] using eventSound
  exact ⟨readerPost,spareExact,eventsExact,representedExact.environment.symm,
    bios_until_steps original,bios_until_raw original⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_list_nil_stack_observed_goal
