import SectorLisp.AssemblyConcretePrimitiveStack
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- A larger allowance is only an arithmetic requirement on the input.
Replacing it with a smaller certified reserve keeps every reader condition,
including the heap, scratch, atomic fields and final name frontier. -/
theorem reader_resources_smaller {initial finalState : AssemblyReader.ReaderState}
    {sp larger smaller : Nat}
    (resources : AssemblyReader.ReaderResources initial finalState sp larger)
    (bounded : smaller≤larger) : AssemblyReader.ReaderResources initial finalState sp smaller := by
  have room := resources.stackRoom
  have table := resources.table
  refine ⟨by omega,resources.stackUpper,resources.heap,by omega,?_,resources.scratch⟩
  intro symbol car cdr defined
  have fields := resources.fields symbol car cdr defined
  omega

theorem reader_name_space_smaller {initial finalState : AssemblyReader.ReaderState}
    {sp larger smaller limit : Nat}
    (space : AssemblyReader.ReaderNameSpace initial finalState sp larger limit)
    (bounded : smaller≤larger) : AssemblyReader.ReaderNameSpace initial finalState sp smaller limit := by
  have floor := space.limitFloor
  exact ⟨space.codeLower,space.fieldsBefore,space.within,by omega⟩

theorem reader_whole_resources_smaller {initial finalState : AssemblyReader.ReaderState}
    {sp larger smaller limit : Nat}
    (whole : AssemblyReader.ReaderWholeResources initial finalState sp larger limit)
    (bounded : smaller≤larger) : AssemblyReader.ReaderWholeResources initial finalState sp smaller limit :=
  ⟨reader_resources_smaller whole.resources bounded,reader_name_space_smaller whole.names bounded⟩

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.reader_resources_smaller
#print axioms SectorLisp.AssemblyConcrete.reader_name_space_smaller
#print axioms SectorLisp.AssemblyConcrete.reader_whole_resources_smaller
