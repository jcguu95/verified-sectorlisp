import SectorLisp.X86.ReaderObjectObservedGoal
import SectorLisp.X86.ReaderStrictAtomObservedRefinement
import SectorLisp.X86.GetObjectListWholeEntry
import SectorLisp.X86.InternReaderReturn

namespace SectorLisp.X86
open AssemblyConcrete
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Whole original arithmetic and spare RAM discharge the actual Intern189
inverse under any operational boundary. No completed machine endpoint or
chosen count is assumed; count/world/events stay those of the supplied run. -/
theorem intern_reader_spare_resource_boundary_return {halt : State → Prop} {count : Nat} {out : State} {after : BiosWorld} {events : List BiosEvent} {reader : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {token : List Byte} {budget limit : Nat}
    (boundary : ReaderCallerBoundary st halt)
    (resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token) (st.regs .sp).toNat budget)
    (allowance : AssemblyReader.localStackAllowance≤budget)
    (spare : ReaderSpareBytes st reader.finish limit) (separate : limit<(st.regs .sp).toNat-2)
    (within : (internName token reader.records reader.finish).finish≤limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (codeSeparate : 471≤reader.finish)
    (fieldsFrontier : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (nonempty : token≠[]) (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (code : RuntimeCodeLoaded st) (entry : st.ip=189) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (run : BiosExecutionUntil halt count st out world after events) :
    ReaderProcedurePost reader (AssemblyReader.internState reader token) st out after
      (.atom (internName token reader.records reader.finish).symbol) ∧
      ReaderSpareBytes out (AssemblyReader.internState reader token).finish limit ∧
      world=after ∧ events=[] := by
  have localRoom : 16≤budget := allowance
  have room := resources.stackRoom
  have names := AssemblyReader.reader_name_frame_intern reader token
  have table := resources.table
  have initialTable : reader.finish<(st.regs .sp).toNat-2 := by have monotone := names.1; omega
  have atomicBelow : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := resources.fields symbol car cdr defined
    omega
  have start : (st.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [rep.evaluation.heap.frontier,encodeCell_toNat rep.evaluation.heap.capacity]
  have countBound : token.length+1<65536 := by omega
  have appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval st (32768+4*reader.eval.data.next) reader.finish token := by
    intro missing
    have appendWithin : reader.finish+token.length+1≤limit := by simpa only [intern_name_new missing] using within
    exact reader_append_resources_of_budget missing resources allowance sourceRoom
      (reader_append_memory_of_spare spare appendWithin codeSeparate fieldsFrontier)
  obtain ⟨post,worldSame,eventSame,preserved⟩ := intern_reader_spare_boundary_return boundary spare separate within
    rep.evaluation tokenRep rep.symbols nonempty start destination countBound code entry es forward zero cs ss
    (by omega) resources.stackUpper atomicBelow (Or.inr (by have upper := resources.stackUpper; omega))
    initialTable appendResources run
  have readerPost : ReaderProcedurePost reader (AssemblyReader.internState reader token) st out after
      (.atom (internName token reader.records reader.finish).symbol) := by
    rw [←worldSame]
    exact intern_reader_post rep start destination countBound post
  exact ⟨readerPost,preserved,worldSame,eventSame⟩

/-- The non-opening Object185 constructor discharges its uniform observed
motive through actual CMP/JE and Intern. Its already-scanned token, DI and
classification are typed entry resources. Full post, spare suffix and empty
Intern effects come from the same arbitrary first-return trace. -/
theorem reader_object_atom_stack_observed_goal
    {reader : AssemblyReader.ReaderState} {token : List Byte} {limit : Nat}
    (different : token≠[40]) (nonempty : token≠[]) :
    ReaderObjectObservedGoal token reader (AssemblyReader.internState reader token) limit
      AssemblyReader.localStackAllowance (.atom (internName token reader.records reader.finish).symbol) [] := by
  intro before world whole spare pre count actual next actualEvents original
  have room := whole.resources.stackRoom
  have localRoom : 16≤AssemblyReader.localStackAllowance := by decide
  have boundary := reader_caller_boundary_strict whole.resources.stackUpper
  obtain ⟨remaining,cost,prefixRun,tail,dispatchSteps,childCode,frame,stack⟩ :=
    get_object_boundary_until_dispatch boundary (by omega) pre.machine.code pre.machine.entry rfl original
  have notByte : ¬readByteReg before .al=BitVec.ofNat 8 40 :=
    fun actual => different (pre.classification.mp actual)
  have childEntry : (getObjectDispatch before).ip=189 := by
    simpa only [if_neg notByte] using frame.entry
  have childRep := get_object_dispatch_reader_rep pre.machine.representation frame
  have childResources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      ((getObjectDispatch before).regs .sp).toNat AssemblyReader.localStackAllowance := by
    simpa only [frame.registers] using whole.resources
  have separate : limit<(before.regs .sp).toNat-2 := by
    have floor := whole.names.limitFloor
    change limit<(before.regs .sp).toNat-16 at floor
    omega
  have childBoundary := reader_intern_boundary_reanchor boundary stack
  obtain ⟨childPost,finalSpare,worldSame,eventSame⟩ :=
    intern_reader_spare_resource_boundary_return childBoundary childResources (Nat.le_refl _)
      (get_object_dispatch_spare_bytes spare frame) (by simpa only [frame.registers] using separate)
      whole.names.within pre.sourceRoom whole.names.codeLower whole.names.fieldsBefore
      childRep (get_object_token_rep pre.token frame) nonempty
      (by simpa only [frame.registers] using pre.destination)
      childCode childEntry (by simpa only [frame.segments] using pre.machine.es)
      (frame.direction.trans pre.machine.forward)
      (by simpa only [readByteReg,frame.registers] using (reader_machine_entry_context pre.machine).2)
      (by simpa only [frame.segments] using pre.machine.cs)
      (by simpa only [frame.segments] using pre.machine.ss) tail
  have post := get_object_dispatch_reader_post frame childPost
  exact ⟨post,finalSpare,eventSame,post.representation.environment.symm,
    bios_until_steps original,bios_until_raw original⟩

/-- Actual opening Object185 CMP/JE preserves the entire input reader and
spare region while producing the real GetList288 entry and the same original
strict first-return suffix. No scanner or completed list endpoint is given. -/
theorem reader_object_opening_observed_prefix
    {reader output : AssemblyReader.ReaderState} {before actual : State}
    {world after : BiosWorld} {value : Ptr} {events actualEvents : List BiosEvent}
    {count budget limit : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (pre : ReaderObjectMachineEntry reader before world [40])
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after actualEvents) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        2 before (getObjectDispatch before) world world [] ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getObjectDispatch before) actual world after actualEvents ∧
      ReaderMachineEntry reader (getObjectDispatch before) world 288 ∧
      AssemblyReader.ReaderWholeResources reader output ((getObjectDispatch before).regs .sp).toNat budget limit ∧
      ReaderSpareBytes (getObjectDispatch before) reader.finish limit ∧
      GetObjectDispatchPost before (getObjectDispatch before) ∧
      (getObjectDispatch before).regs .sp=before.regs .sp := by
  have room := whole.resources.stackRoom
  have boundary := reader_caller_boundary_strict whole.resources.stackUpper
  obtain ⟨remaining,cost,prefixRun,tail,dispatchSteps,loaded,frame,stack⟩ :=
    get_object_boundary_until_dispatch boundary (by omega) pre.machine.code pre.machine.entry rfl original
  have opening : readByteReg before .al=BitVec.ofNat 8 40 := (pre.classification.mpr rfl).trans (by decide)
  have target : (getObjectDispatch before).ip=288 := by
    simpa only [if_pos opening] using frame.entry
  have represented := get_object_dispatch_reader_rep pre.machine.representation frame
  have childEntry : ReaderMachineEntry reader (getObjectDispatch before) world 288 :=
    ⟨represented,loaded,target,frame.direction.trans pre.machine.forward,
      (congrFun frame.segments .cs).trans pre.machine.cs,(congrFun frame.segments .es).trans pre.machine.es,
      (congrFun frame.segments .ss).trans pre.machine.ss,(congrFun frame.registers .bx).trans pre.machine.bx⟩
  have childWhole : AssemblyReader.ReaderWholeResources reader output
      ((getObjectDispatch before).regs .sp).toNat budget limit := by
    simpa only [frame.registers] using whole
  exact ⟨remaining,cost,prefixRun,tail,childEntry,childWhole,
    get_object_dispatch_spare_bytes spare frame,frame,stack⟩

/-- Opening ObjectStack.list applies a genuinely uniform List288 observed IH
to the actual extracted suffix. Complete parent post and exact effects are
transported through the same read-only frame; general List remains a mutual
induction duty, not an assumed successful selected child trace. -/
theorem reader_object_list_stack_observed_goal
    {reader output : AssemblyReader.ReaderState} {limit budget : Nat}
    {value : Ptr} {events : List BiosEvent}
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (listObserved : ReaderListObservedGoal reader output limit budget value events) :
    ReaderObjectObservedGoal [40] reader output limit budget value events := by
  intro before world whole spare pre count actual next actualEvents original
  obtain ⟨remaining,cost,prefixRun,tail,childEntry,childWhole,childSpare,frame,stack⟩ :=
    reader_object_opening_observed_prefix certificate whole spare pre original
  have childObserved : BiosExecutionUntil
      (fun current => ((getObjectDispatch before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (getObjectDispatch before) actual world next actualEvents := by
    simpa only [stack] using tail
  obtain ⟨childPost,finalSpare,eventSame,worldSame,childCpu,childBios⟩ :=
    listObserved (getObjectDispatch before) world childWhole childSpare childEntry
      remaining actual next actualEvents childObserved
  have post := get_object_dispatch_reader_post frame childPost
  exact ⟨post,finalSpare,eventSame,worldSame,bios_until_steps original,bios_until_raw original⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_reader_spare_resource_boundary_return
#print axioms SectorLisp.X86.reader_object_atom_stack_observed_goal
#print axioms SectorLisp.X86.reader_object_opening_observed_prefix
#print axioms SectorLisp.X86.reader_object_list_stack_observed_goal
