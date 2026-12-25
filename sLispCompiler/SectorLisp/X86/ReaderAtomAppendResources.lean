import SectorLisp.X86.RuntimeReadFirstReturnRefinement
import SectorLisp.X86.GetObjectReaderWholePrefix
import SectorLisp.X86.InternReaderSpareExecution

namespace SectorLisp.X86

open AssemblyConcrete

/-- Original whole atom resources and inclusive zero RAM supply every
missing-name append obligation before any CALL. The semantic computed final
frontier gives both the initial empty byte and the ten-byte scan separation. -/
theorem reader_atom_append_resources_of_whole {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before : State} {result : TokenScanResult} {budget limit : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (whole : AssemblyReader.ReaderWholeResources reader (readerAtomState context reader result)
      (before.regs .sp).toNat budget limit)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes before reader.finish limit)
    (missing : firstInitialName result.token reader.records=none) :
    GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish result.token := by
  have exactResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader result.token)
      (before.regs .sp).toNat budget :=
    ⟨whole.resources.stackRoom,whole.resources.stackUpper,whole.resources.heap,whole.resources.table,
      whole.resources.fields,whole.resources.scratch⟩
  have sourceRoom := reader_scan_token_source_room observed
    (by change reader.eval.data.next≤reader.eval.data.next; omega) whole.resources
  have within : reader.finish+result.token.length+1≤limit := by
    have bound := whole.names.within
    change (internName result.token reader.records reader.finish).finish≤limit at bound
    simpa only [intern_name_new missing] using bound
  have memory := reader_append_memory_of_spare spare within whole.names.codeLower whole.names.fieldsBefore
  have resources := reader_append_resources_of_budget missing exactResources allowance sourceRoom memory
  refine ⟨resources,?_⟩
  have table := whole.resources.table
  change (internName result.token reader.records reader.finish).finish<(before.regs .sp).toNat-budget at table
  rw [intern_name_new missing] at table
  change reader.finish+result.token.length+1<(before.regs .sp).toNat-budget at table
  change 16≤budget at allowance
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_atom_append_resources_of_whole
