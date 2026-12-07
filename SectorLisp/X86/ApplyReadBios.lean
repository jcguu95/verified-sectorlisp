import SectorLisp.X86.ReadBuiltinEntryBios
import SectorLisp.X86.ReaderMachineRefinement
import SectorLisp.AssemblyReadHeap

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The pure reader derivation supplies monotone allocation and old heap
agreement. Its general post therefore gives Apply without falsely requiring
CX preservation or restoration of READ lookahead/cache in DX/BP. -/
theorem reader_read_apply_post {reader output : AssemblyReader.ReaderState}
    {before out : State} {after : BiosWorld} {value : Ptr} {events : List BiosEvent}
    (run : AssemblyReader.Read readerMachineContext reader output value events)
    (post : ReaderProcedurePost reader output before out after value) :
    ApplyProcedurePost reader.eval output.eval before out value := by
  have heap := AssemblyReader.read_heap_frame run
  exact ⟨post.representation.evaluation,post.code,post.result,post.resultBound,post.returned,
    post.stack,post.bx,post.segments,post.direction,post.interrupt,post.trap,post.caller,heap.1,heap.2.1⟩

/-- Full actual READ Apply334: eleven CPU dispatch instructions reach Read182,
then finite pure reader semantics and its stack/resources invoke the proved
reader mutual forward theorem. No reader child machine outcome is a premise.
The exact events, world, result, original Apply caller, output name table and
spare interval are retained. Instantiating global evaluator PrimitiveEffects
and PRINT remains a separate integration obligation. -/
theorem apply_read_bios_from_reader {reader output : AssemblyReader.ReaderState} {st : State}
    {arguments first rest value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (st.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes st reader.finish limit)
    (rep : ReadBuiltinInputRep reader st)
    (cell : AssemblyLisp.fetch reader.eval arguments = some (first,rest))
    (operatorWord : st.regs .ax = 23) (argumentsWord : st.regs .si = encodePtr arguments)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (es : st.segments .es = 0x7c0) (ss : st.segments .ss = 0x7c0) (bx : st.regs .bx = 2)
    (auxiliary : Bool) :
    ∃ (readerSteps : Nat) (out : State),
      BiosExecution (11+readerSteps) st out reader.eval.world output.eval.world events ∧
      ApplyProcedurePost reader.eval output.eval st out value ∧
      AssemblyReaderRep output out output.eval.world ∧
      ReaderSpareBytes out output.finish limit ∧
      AssemblyReader.Read readerMachineContext reader output value events := by
  have dispatch := apply_read_entry_bios rep cell operatorWord argumentsWord code entry auxiliary
  let readEntry := readBuiltinPrepare (carBranch4 (builtinHeader4 (applyDispatch auxiliary st)))
  have entryPost : ReadBuiltinEntryPost reader st readEntry first := dispatch.2
  have entryWhole : AssemblyReader.ReaderWholeResources reader output (readEntry.regs .sp).toNat budget limit := by
    rw [entryPost.frame.stack]
    exact whole
  have entrySpare : ReaderSpareBytes readEntry reader.finish limit := by
    refine ⟨spare.ordered,spare.bounded,?_⟩
    intro offset above below
    simpa [entryPost.memory,entryPost.frame.segments] using spare.bytes offset above below
  have pre : ReaderMachineEntry reader readEntry reader.eval.world 182 :=
    ⟨entryPost.representation,entryPost.code,entryPost.entry,entryPost.frame.direction.trans forward,
      (congrFun entryPost.frame.segments .cs).trans cs,(congrFun entryPost.frame.segments .es).trans es,
      (congrFun entryPost.frame.segments .ss).trans ss,entryPost.frame.bx.trans bx⟩
  have realization := read_stack_machine_forward environment certificate
  obtain ⟨readerSteps,out,after,architecture,bios,readerPost,remainingSpare⟩ :=
    realization entryWhole entrySpare pre
  have semantics := AssemblyReader.read_stack_semantics certificate
  have calleePost := reader_read_apply_post semantics readerPost
  have world : after = output.eval.world := readerPost.representation.environment.symm
  subst after
  have wholeBios : BiosExecution (11+readerSteps) st out reader.eval.world output.eval.world events := by
    simpa only [List.nil_append] using bios_execution_append dispatch.1 bios
  exact ⟨readerSteps,out,wholeBios,
    apply_tail_apply_post_compose entryPost.frame calleePost whole.resources.stackUpper,
    readerPost.representation,remainingSpare,semantics⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_read_apply_post
#print axioms SectorLisp.X86.apply_read_bios_from_reader
