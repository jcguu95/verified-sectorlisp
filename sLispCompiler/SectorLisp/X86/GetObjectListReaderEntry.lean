import SectorLisp.X86.GetObjectFrames
import SectorLisp.X86.AssemblyReaderRep
import SectorLisp.AssemblyReadResources

namespace SectorLisp.X86

/-- The true read-only CMP/JE pair preserves the complete reader state,
including pending input, ordered symbols and external world. -/
theorem get_object_dispatch_reader_rep {reader : AssemblyReader.ReaderState}
    {before middle : State} {world : BiosWorld}
    (rep : AssemblyReaderRep reader before world) (frame : GetObjectDispatchPost before middle) :
    AssemblyReaderRep reader middle world := by
  have pending : readByteReg middle .dl=reader.pending := by
    simpa only [readByteReg,frame.registers] using rep.pending
  exact ⟨get_object_dispatch_eval_memory rep.evaluation frame,
    get_object_symbol_scan rep.symbols frame,pending,rep.environment⟩

/-- Dispatcher SP is unchanged. A nested list therefore inherits the same
semantic resource budget, with no additional persistent CALL save here. -/
theorem get_object_dispatch_reader_resources {reader finalState : AssemblyReader.ReaderState}
    {before middle : State} {budget : Nat}
    (resources : AssemblyReader.ReaderResources reader finalState (before.regs .sp).toNat budget)
    (frame : GetObjectDispatchPost before middle) :
    AssemblyReader.ReaderResources reader finalState (middle.regs .sp).toNat budget := by
  simpa only [frame.registers] using resources

/-- The actual opening-byte185 CMP/JE reaches288, preserving full reader
representation and the dispatcher frame. This constructs only the list entry;
recursive list execution and correctness are subsequent induction obligations. -/
theorem get_object_list_reader_entry {reader : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (opening : readByteReg before .al=40) :
    ArchitectureCore.Steps 2 before (getObjectDispatch before) ∧
      BiosExecution 2 before (getObjectDispatch before) world world [] ∧
      RuntimeCodeLoaded (getObjectDispatch before) ∧
      AssemblyReaderRep reader (getObjectDispatch before) world ∧
      (getObjectDispatch before).ip=288 ∧ GetObjectDispatchPost before (getObjectDispatch before) := by
  have actual := get_object_dispatch_execution code entry world
  have frame := actual.2.2.2.1
  have openingCanonical : readByteReg before .al=BitVec.ofNat 8 40 := opening
  have target : (getObjectDispatch before).ip=288 := by
    simpa only [if_pos openingCanonical] using frame.entry
  exact ⟨actual.1,actual.2.1,actual.2.2.1,get_object_dispatch_reader_rep rep frame,target,frame⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_dispatch_reader_rep
#print axioms SectorLisp.X86.get_object_dispatch_reader_resources
#print axioms SectorLisp.X86.get_object_list_reader_entry
