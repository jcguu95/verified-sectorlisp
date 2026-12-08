import SectorLisp.X86.ReaderStrictObjectPrefix
import SectorLisp.X86.ReaderObjectObservedGoal

namespace SectorLisp.X86

open AssemblyConcrete

/-- The actual READ scanner yields the prepared Object185 entry from the
same arbitrary strict first-return observation. Counts, ordered effects,
caller RAM, whole child resources and spare bytes are outputs, so the
recursive object IH applies without a chosen successful child execution. -/
theorem reader_read_observed_object_prefix (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {before actual : State} {world after : BiosWorld} {count budget objectBudget limit : Nat}
    {value : Ptr} {events actualEvents : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value events budget)
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (smaller : objectBudget≤budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (pre : ReaderMachineEntry reader before world 182)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after actualEvents) :
    ∃ (prefixCount remaining : Nat) (child : State) (scanWorld : BiosWorld) (tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧
      actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++tailEvents ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before child world scanWorld (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual scanWorld after tailEvents ∧
      GetObjectReaderPrefixPost reader before child scanWorld result ∧
      ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld result.token ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (child.regs .sp).toNat objectBudget limit ∧
      ReaderSpareBytes child reader.finish limit ∧ child.regs .sp=before.regs .sp ∧
      scanWorld=(AssemblyReader.scanState readerMachineContext reader result).eval.world := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤budget at allowance
  have resources := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  have separate : limit<(before.regs .sp).toNat-10 := by
    have floor := whole.names.limitFloor
    omega
  obtain ⟨scanCount,remaining,stopped,returned,scanWorld,scanEvents,tailEvents,computed,
      cost,eventOrder,scanRun,suffixSteps,prefixRun,callerTail,observed,
      tokenPost,returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_object_boundary_token_return (reader_caller_boundary_strict resources.upper) (firmware.assumptions reader) pre.representation.evaluation pre.representation.symbols
      pre.code pre.entry room pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero original
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some computed := by
    rw [←pre.representation.pending,pre.representation.environment]
    exact observed
  have same : computed=result := Option.some.inj (semanticObserved.symm.trans observedScan)
  subst computed
  have prepared := get_object_token_entry_resources pre.representation.evaluation pre.representation.symbols
    pre.code pre.entry pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_object_token_until_call pre.code pre.entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getObjectTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans pre.representation.pending,pre.representation.environment⟩
  have calledSpare : ReaderSpareBytes (getObjectTokenCall before) reader.finish limit :=
    get_object_token_call_spare_bytes spare pre.representation.evaluation.heap.ds pre.cs pre.ss (Nat.le_trans (by decide : 514≤522) resources.lower) resources.upper (by omega)
  obtain ⟨scanResult,scanResultObserved,scanCpu,scanBios,actualScanPost,represented,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) (firmware.assumptions reader)
      calledRep prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have scanResultSame : scanResult=result := Option.some.inj (scanResultObserved.symm.trans observedScan)
  subst scanResult
  have callRegs := get_object_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have callContext : tokenReaderContext (getObjectTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,callBx]
  have representedCaller : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) returned scanWorld := by
    simpa only [callContext] using represented
  have representedExact : AssemblyReaderRep (AssemblyReader.scanState readerMachineContext reader result) returned scanWorld := by
    simpa only [context] using representedCaller
  have scanEventsExact : scanEvents=AssemblyReader.scanEvents readerMachineContext reader result := by
    simpa only [callContext,context] using scanTrace
  have destination : (returned.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
    rw [tokenPost.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := tokenPost.tokenRep.bound
    omega
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord returned .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact get_object_token_return_caller_word tokenPost pre.entry pre.ss resources.lower resources.upper above bounded
  have scannerPost : GetObjectReaderPrefixPost reader before returned scanWorld result :=
    ⟨representedCaller,tokenPost.code,returnedEntry,tokenPost.tokenRep,classification,destination,nonempty,returnedStack,
      tokenPost.segments.trans callRegs.2.2.1,
      tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2),
      tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2),
      tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2),
      (tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx,caller⟩
  have objectMachine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) returned scanWorld 185 :=
    ⟨representedExact,tokenPost.code,returnedEntry,scannerPost.direction.trans pre.forward,
      (congrFun scannerPost.segments .cs).trans pre.cs,(congrFun scannerPost.segments .es).trans pre.es,
      (congrFun scannerPost.segments .ss).trans pre.ss,scannerPost.bx.trans pre.bx⟩
  have sourceRoom : 32768+4*reader.eval.data.next+result.token.length+1<65536 :=
    reader_scan_token_source_room observedScan heap.1 whole.resources
  have objectEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result) returned scanWorld result.token :=
    ⟨objectMachine,scannerPost.token,scannerPost.destination,scannerPost.classification,sourceRoom⟩
  have objectWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      output (returned.regs .sp).toNat objectBudget limit := by
    rw [returnedStack]
    exact AssemblyReader.reader_whole_resources_scan (context := readerMachineContext) observedScan whole smaller
  rw [scanEventsExact] at eventOrder prefixRun
  exact ⟨scanCount+3,remaining,returned,scanWorld,tailEvents,cost,eventOrder,prefixRun,callerTail,
    scannerPost,objectEntry,objectWhole,returnedSpare,returnedStack,representedExact.environment.symm⟩

/-- The uniform Object185 IH handles the actual prepared child of READ182.
This is the Read.token induction step, preserving the original finite budget,
actual endpoint and ordered BIOS effects without a machine-completion oracle. -/
theorem reader_read_token_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {limit objectBudget : Nat} {value : Ptr} {objectEvents : List BiosEvent}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (objectCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value objectEvents objectBudget)
    (objectObserved : ReaderObjectObservedGoal result.token (AssemblyReader.scanState readerMachineContext reader result)
      output limit objectBudget value objectEvents) :
    ReaderReadObservedGoal reader output limit (AssemblyReader.readStackBudget objectBudget) value
      (AssemblyReader.scanEvents readerMachineContext reader result++objectEvents) := by
  intro before world whole spare pre count actual next actualEvents original
  have certificate := AssemblyReader.ReadStack.token observedScan objectCertificate
  obtain ⟨prefixCount,remaining,child,scanWorld,tailEvents,cost,eventOrder,prefixRun,tail,
      scannerPost,objectEntry,objectWhole,objectSpare,stack,scanWorldExact⟩ :=
    reader_read_observed_object_prefix firmware certificate observedScan (Nat.le_max_right _ _)
      whole spare pre original
  have childObserved : BiosExecutionUntil (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual scanWorld next tailEvents := by
    simpa only [stack] using tail
  obtain ⟨objectPost,finalSpare,objectEventsExact,worldExact,objectCpu,objectBios⟩ :=
    objectObserved child scanWorld objectWhole objectSpare objectEntry remaining actual next tailEvents childObserved
  have context := (reader_machine_entry_context pre).1
  have objectPostCaller : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output child actual next value := by
    simpa only [context] using objectPost
  have parentPost := get_object_reader_prefix_return_transport scannerPost objectPostCaller whole.resources.stackUpper
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++objectEvents := by
    simpa only [objectEventsExact] using eventOrder
  exact ⟨parentPost,finalSpare,eventsExact,worldExact,bios_until_steps original,bios_until_raw original⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_read_observed_object_prefix
#print axioms SectorLisp.X86.reader_read_token_stack_observed_goal
