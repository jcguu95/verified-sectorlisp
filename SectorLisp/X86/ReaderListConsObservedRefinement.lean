import SectorLisp.X86.ReaderListNilObservedRefinement
import SectorLisp.X86.ReaderObjectObservedGoal
import SectorLisp.X86.ReaderListConsBoundaryReturn
import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetListConsWholeExecution
import SectorLisp.X86.GetListReaderPrefixReturn
import SectorLisp.X86.GetTokenProcedureCharacter

namespace SectorLisp.X86

open AssemblyConcrete

/-- The same whole nonclosing List observation supplies its actual scanner,
return and dispatch, full branch entry and smaller whole/spare resources. -/
theorem reader_list_cons_observed_prefix (firmware : ReaderFirmwareEnvironment)
    {reader headState tailState : AssemblyReader.ReaderState} {result : TokenScanResult}
    {before actual : State} {world after : BiosWorld} {count headBudget tailBudget limit : Nat}
    {head tail : Ptr} {headEvents tailEvents actualEvents : List BiosEvent}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources reader (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before reader.finish limit) (pre : ReaderMachineEntry reader before world 288)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after actualEvents) :
    ∃ (prefixCount remaining : Nat) (child : State) (scanWorld : BiosWorld) (tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧
      actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++tailEvents ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before child world scanWorld (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual scanWorld after tailEvents ∧
      GetListReaderPrefixPost reader before child scanWorld result ∧
      ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld 295 ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        (AssemblyReader.allocState tailState head tail) (child.regs .sp).toNat
        (AssemblyReader.listStackBudget headBudget tailBudget) limit ∧
      ReaderSpareBytes child reader.finish limit ∧
      (readByteReg child .al=40 ↔ result.token=[40]) ∧
      (child.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      32768+4*reader.eval.data.next+result.token.length+1<65536 := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have semantic := AssemblyReader.ReadList.cons observedScan nonclosing
    (AssemblyReader.object_stack_semantics headCertificate) (AssemblyReader.list_stack_semantics tailCertificate)
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have resources := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by
    have localAllowance := bounds.1
    change 16≤AssemblyReader.listStackBudget headBudget tailBudget at localAllowance
    omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  have separate : limit<(before.regs .sp).toNat-10 := by
    have floor := whole.names.limitFloor
    have localAllowance := bounds.1
    change 16≤AssemblyReader.listStackBudget headBudget tailBudget at localAllowance
    omega
  obtain ⟨scanCount,remaining,stopped,returned,child,scanWorld,scanEvents,tailEvents,computed,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,childStack,classification,nonempty,lastKey⟩ :=
    get_list_boundary_token_branch (reader_caller_boundary_strict resources.upper) (firmware.assumptions reader)
      pre.representation.evaluation pre.representation.symbols pre.code pre.entry room pre.forward pre.cs pre.es pre.ss
      resources.lower resources.upper resources.fields resources.table zero original
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some computed := by
    rw [←pre.representation.pending,pre.representation.environment]
    exact observed
  have same : computed=result := Option.some.inj (semanticObserved.symm.trans observedScan)
  subst computed
  have prepared := get_list_token_entry_resources pre.representation.evaluation pre.representation.symbols
    pre.code pre.entry pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_list_token_until_call pre.code pre.entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getListTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans pre.representation.pending,pre.representation.environment⟩
  have calledSpare : ReaderSpareBytes (getListTokenCall before) reader.finish limit :=
    get_list_token_call_spare_bytes spare pre.representation.evaluation.heap.ds pre.cs pre.ss (Nat.le_trans (by decide : 514≤522) resources.lower) resources.upper (by omega)
  obtain ⟨scanResult,scanResultObserved,scanCpu,scanBios,actualScanPost,represented,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) (firmware.assumptions reader)
      calledRep prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have scanResultSame : scanResult=result := Option.some.inj (scanResultObserved.symm.trans observedScan)
  subst scanResult
  have callRegs := get_list_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have callContext : tokenReaderContext (getListTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,callBx]
  have representedCaller : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) returned scanWorld := by
    simpa only [callContext] using represented
  have scanEventsExact : scanEvents=AssemblyReader.scanEvents readerMachineContext reader result := by
    simpa only [callContext,context] using scanTrace
  have childRepCaller : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) child scanWorld :=
    ⟨get_list_dispatch_eval_memory representedCaller.evaluation branch.frame,branch.symbols,branch.pending,representedCaller.environment⟩
  have childRep : AssemblyReaderRep (AssemblyReader.scanState readerMachineContext reader result) child scanWorld := by
    simpa only [context] using childRepCaller
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord child .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    have unchanged : loadWord child .ss offset=loadWord returned .ss offset := by
      simp only [loadWord,branch.frame.memory,branch.frame.segments]
    exact unchanged.trans (get_list_token_return_caller_word tokenPost pre.entry pre.ss resources.lower resources.upper above bounded)
  have prefixPost : GetListReaderPrefixPost reader before child scanWorld result :=
    ⟨childRepCaller,branch.code,branch.entry,branch.token,childStack,
      branch.frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      branch.frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      branch.frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      branch.frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun branch.frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx),caller⟩
  have childPre : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld 295 :=
    ⟨childRep,branch.code,(by simpa only [if_neg nonclosing] using branch.entry),
      prefixPost.direction.trans pre.forward,(congrFun prefixPost.segments .cs).trans pre.cs,
      (congrFun prefixPost.segments .es).trans pre.es,(congrFun prefixPost.segments .ss).trans pre.ss,
      prefixPost.bx.trans pre.bx⟩
  have childWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      (AssemblyReader.allocState tailState head tail) (child.regs .sp).toNat
      (AssemblyReader.listStackBudget headBudget tailBudget) limit := by
    rw [childStack]
    exact AssemblyReader.reader_whole_resources_scan observedScan whole (Nat.le_refl _)
  have childSpare : ReaderSpareBytes child reader.finish limit := by
    refine ⟨returnedSpare.ordered,returnedSpare.bounded,?_⟩
    intro offset above below
    rw [branch.frame.memory,branch.frame.segments]
    exact returnedSpare.bytes offset above below
  have calledObserved : scanToken (readByteReg (getListTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact observed
  have opening := (get_token_procedure_character (firmware.assumptions reader) prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanTail calledObserved tokenPost).2
  have childOpening : readByteReg child .al=40 ↔ result.token=[40] := by
    simpa only [readByteReg,branch.frame.registers] using opening
  have destination : (child.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have sourceRoom : 32768+4*reader.eval.data.next+result.token.length+1<65536 :=
    reader_scan_token_source_room observedScan heap.1 whole.resources
  rw [scanEventsExact] at eventOrder prefixRun
  exact ⟨scanCount+5,remaining,child,scanWorld,tailEvents,cost,eventOrder,prefixRun,callerTail,
    prefixPost,childPre,childWhole,childSpare,childOpening,destination,sourceRoom⟩

/-- Consume the real head CALL from an active arbitrary caller trace. -/
theorem get_list_object_boundary_until_call {halt : State → Prop} {count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=1+remaining ∧
      BiosExecutionUntil halt remaining (getListObjectCall before) out world after events := by
  obtain ⟨auxiliary,remaining,cost,tail⟩ := get_list_until_cpu_head code .objectCall entry
    (reader_boundary_until_nonempty active run) run
  have fixed : RuntimeCore.execute auxiliary (getListSiteInstruction .objectCall) 3 before=getListObjectCall before := rfl
  simp only [getListSiteLength] at tail
  rw [fixed] at tail
  exact ⟨remaining,by omega,tail⟩

/-- Actual PUSH298/CALL299 retain the original parent halt and tail events.
The stack-save guards and writable-code separation are proved from the head
return frame and original whole budget. No child endpoint is supplied. -/
theorem get_list_tail_boundary_until_call {halt : State → Prop} {count : Nat}
    {original before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (boundary : ReaderCallerBoundary original halt) (covered : 2≤(original.regs .sp).toNat)
    (stack : before.regs .sp=original.regs .sp)
    (code : RuntimeCodeLoaded before) (entry : before.ip=298)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (getListTailCall before) out world after events := by
  have active := reader_caller_boundary_same_active boundary stack
  obtain ⟨pushAux,pushCount,pushCost,pushTail⟩ := get_list_until_cpu_head code .saveHead entry
    (reader_boundary_until_nonempty active run) run
  have pushFixed : RuntimeCore.execute pushAux (getListSiteInstruction .saveHead) 1 before=getListSaveHead before := rfl
  simp only [getListSiteLength] at pushTail
  rw [pushFixed] at pushTail
  have layout : StackWordLayout before (before.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode : RuntimeCodeLoaded (getListSaveHead before) := push_runtime_loaded code layout (.reg .ax) 1
  have savedEntry : (getListSaveHead before).ip=299 := by
    change before.ip+1=299
    rw [entry]
    rfl
  have savedStack : (getListSaveHead before).regs .sp=original.regs .sp-2 := by
    change before.regs .sp-2=original.regs .sp-2
    rw [stack]
  have savedActive := reader_caller_boundary_saved_active boundary covered savedStack
  obtain ⟨callAux,remaining,callCost,tail⟩ := get_list_until_cpu_head savedCode .tailCall savedEntry
    (reader_boundary_until_nonempty savedActive pushTail) pushTail
  have callFixed : RuntimeCore.execute callAux (getListSiteInstruction .tailCall) 3 (getListSaveHead before)=getListTailCall before := rfl
  simp only [getListSiteLength] at tail
  rw [callFixed] at tail
  exact ⟨remaining,by omega,tail⟩

/-- The nonempty295 induction step cuts both recursive observations from the
same original parent trace. Child strict endpoints follow numerically from
the parent endpoint and actual CALL stack decrements. Uniform child motives
then derive posts/spare/effects, and the actual eight-step Cons suffix closes
the parent. Child completion and return length are never premises. -/
theorem reader_list_cons_branch_observed
    {input headState tailState : AssemblyReader.ReaderState} {token : List Byte}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (headObserved : ReaderObjectObservedGoal token input headState limit headBudget head headEvents)
    (tailObserved : ReaderListObservedGoal headState tailState limit tailBudget tail tailEvents)
    {before actual : State} {world next : BiosWorld} {count : Nat} {actualEvents : List BiosEvent}
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before input.finish limit) (pre : ReaderMachineEntry input before world 295)
    (tokenRep : ScratchTokenRep before (32768+4*input.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*input.eval.data.next+token.length)
    (sourceRoom : 32768+4*input.eval.data.next+token.length+1<65536)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next actualEvents) :
    ReaderProcedurePost input (AssemblyReader.allocState tailState head tail) before actual next (.cell tailState.eval.data.next) ∧
    ReaderSpareBytes actual (AssemblyReader.allocState tailState head tail).finish limit ∧
    actualEvents=headEvents++tailEvents ∧ next=(AssemblyReader.allocState tailState head tail).eval.world ∧
    ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next actualEvents := by
  have boundary := reader_caller_boundary_strict whole.resources.stackUpper
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  obtain ⟨headPre,headRep,headWhole,headSpare,headClassification,headDestination⟩ :=
    get_list_whole_head_entry headCertificate tailCertificate whole spare pre.representation tokenRep classification destination
      pre.code pre.entry pre.cs pre.ss
  have headMachine : ReaderMachineEntry input (getListObjectCall before) world 185 :=
    ⟨headRep,headPre.code,headPre.entry,
      (congrArg (fun flags => flags.direction) headPre.flags).trans pre.forward,
      (congrFun headPre.segments .cs).trans pre.cs,(congrFun headPre.segments .es).trans pre.es,
      (congrFun headPre.segments .ss).trans pre.ss,(headPre.registers .bx (by decide)).trans pre.bx⟩
  have headEntry : ReaderObjectMachineEntry input (getListObjectCall before) world token :=
    ⟨headMachine,headPre.tokenRep,headDestination,headClassification,sourceRoom⟩
  obtain ⟨headRemainder,headCallCost,headCallTail⟩ := get_list_object_boundary_until_call pre.code pre.entry
    (reader_caller_boundary_same_active boundary rfl) original
  have parentStopped := bios_until_stopped original
  have headEndpoint : ((getListObjectCall before).regs .sp).toNat<(actual.regs .sp).toNat := by
    rw [headPre.stackNat]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) parentStopped
  obtain ⟨headCount,remaining,headReturn,headWorld,headActualEvents,afterHeadEvents,
      headCutCost,headEventOrder,headRun,headGuarded,afterHead⟩ := bios_until_first_cut (cut := fun current : State => ((getListObjectCall before).regs .sp).toNat < (current.regs .sp).toNat) headCallTail headEndpoint
  obtain ⟨headPost,headSpareOut,headEventsExact,headWorldExact,headCpu,headBios⟩ :=
    headObserved (getListObjectCall before) world headWhole headSpare headEntry headCount headReturn headWorld headActualEvents headRun
  have headFrame := get_list_head_return_bridge headPre headPost
  obtain ⟨tailPre,tailRep,tailWhole,tailSpare⟩ :=
    get_list_whole_tail_entry headCertificate tailCertificate whole headPre headPost headSpareOut pre.forward pre.cs pre.es pre.ss pre.bx
  have tailEntry : ReaderMachineEntry headState (getListTailCall headReturn) headWorld 288 :=
    ⟨tailRep,tailPre.code,tailPre.entry,tailPre.forward,tailPre.cs,tailPre.es,tailPre.ss,
      (tailPre.registers .bx (by decide)).trans (headFrame.bx.trans pre.bx)⟩
  have headLower : 516≤(headReturn.regs .sp).toNat := by
    rw [headFrame.stack]
    have tailLocal := AssemblyReader.list_stack_local tailCertificate
    change 16≤tailBudget at tailLocal
    omega
  have headUpper : (headReturn.regs .sp).toNat+1<32768 := by rw [headFrame.stack]; exact whole.resources.stackUpper
  obtain ⟨tailRemainder,tailCallCost,tailCallTail⟩ := get_list_tail_boundary_until_call boundary (by omega) headFrame.stack
    headFrame.code headFrame.entry ((congrFun headFrame.segments .cs).trans pre.cs)
      ((congrFun headFrame.segments .ss).trans pre.ss) headLower headUpper afterHead
  have tailEndpoint : ((getListTailCall headReturn).regs .sp).toNat<(actual.regs .sp).toNat := by
    rw [tailPre.stackNat,headFrame.stack]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) parentStopped
  obtain ⟨tailCount,suffixCount,tailReturn,tailWorld,tailActualEvents,suffixEvents,
      tailCutCost,tailEventOrder,tailRun,tailGuarded,suffix⟩ := bios_until_first_cut (cut := fun current : State => ((getListTailCall headReturn).regs .sp).toNat < (current.regs .sp).toNat) tailCallTail tailEndpoint
  obtain ⟨tailPost,tailSpareOut,tailEventsExact,tailWorldExact,tailCpu,tailBios⟩ :=
    tailObserved (getListTailCall headReturn) headWorld tailWhole tailSpare tailEntry tailCount tailReturn tailWorld tailActualEvents tailRun
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have tailFrame := get_list_tail_procedure_bridge tailPre tailSemantic tailPost headUpper
  have suffixStack : tailReturn.regs .sp=before.regs .sp-2 := by rw [tailFrame.stack,headFrame.stack]
  have suffixStackNat : (tailReturn.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [suffixStack]
    exact word_decrement_toNat _ 2 (by omega)
  obtain ⟨suffixCost,outSame,worldSame,suffixEmpty,consPost⟩ := get_list_cons_boundary_return boundary (by omega)
    tailFrame.representation.evaluation tailFrame.savedHead tailFrame.tailWord tailFrame.headBound tailFrame.tailBound
    tailFrame.code tailFrame.entry whole.resources.heap (tailFrame.bx.trans (headFrame.bx.trans pre.bx)) tailFrame.cs tailFrame.ss
    (by rw [suffixStackNat]; have bound := tailPre.lower; rw [tailPre.stackNat,headFrame.stack] at bound; omega)
    (by rw [suffixStackNat]; have upper := whole.resources.stackUpper; omega) suffixStack suffix
  have headBiosExact : BiosExecution headCount (getListObjectCall before) headReturn world headWorld headEvents := by
    rw [←headEventsExact]
    exact headBios
  have tailBiosExact : BiosExecution tailCount (getListTailCall headReturn) tailReturn headWorld tailWorld tailEvents := by
    rw [←tailEventsExact]
    exact tailBios
  have composed := get_list_cons_whole_execution pre.representation tokenRep pre.code pre.entry (by omega)
    headCertificate tailCertificate whole headBiosExact headPost headSpareOut tailBiosExact tailPost tailSpareOut
      pre.forward pre.cs pre.es pre.ss pre.bx
  have eventSound : actualEvents=headEvents++tailEvents := by
    rw [headEventOrder,tailEventOrder,suffixEmpty,List.append_nil,headEventsExact,tailEventsExact]
  have finalPost : ReaderProcedurePost input (AssemblyReader.allocState tailState head tail) before actual next (.cell tailState.eval.data.next) := by
    rw [outSame,worldSame]
    exact composed.2.2.1
  have finalSpare : ReaderSpareBytes actual (AssemblyReader.allocState tailState head tail).finish limit := by
    rw [outSame]
    exact composed.2.2.2
  have worldSound : next=(AssemblyReader.allocState tailState head tail).eval.world := by
    rw [worldSame]
    exact tailWorldExact
  exact ⟨finalPost,finalSpare,eventSound,worldSound,bios_until_steps original,bios_until_raw original⟩

/-- The actual nonclosing constructor discharges the common strict List
observed motive from genuinely uniform head Object185 and tail List288 IHs.
Both recursive executions are extracted from the arbitrary original trace;
all saved frames and final allocation/spare/effects are derived. -/
theorem reader_list_cons_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader headState tailState : AssemblyReader.ReaderState} {result : TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (headObserved : ReaderObjectObservedGoal result.token (AssemblyReader.scanState readerMachineContext reader result)
      headState limit headBudget head headEvents)
    (tailObserved : ReaderListObservedGoal headState tailState limit tailBudget tail tailEvents) :
    ReaderListObservedGoal reader (AssemblyReader.allocState tailState head tail) limit
      (AssemblyReader.listStackBudget headBudget tailBudget) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents) := by
  intro before world whole spare pre count actual next actualEvents original
  obtain ⟨prefixCount,remaining,child,scanWorld,branchEvents,cost,eventOrder,prefixRun,callerTail,
      prefixPost,childPre,childWhole,childSpare,classification,destination,sourceRoom⟩ :=
    reader_list_cons_observed_prefix firmware observedScan nonclosing headCertificate tailCertificate whole spare pre original
  have childRun : BiosExecutionUntil (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual scanWorld next branchEvents := by
    simpa only [prefixPost.stack] using callerTail
  obtain ⟨branchPost,finalSpare,branchEventsExact,worldExact,branchCpu,branchBios⟩ :=
    reader_list_cons_branch_observed headCertificate tailCertificate headObserved tailObserved
      childWhole childSpare childPre prefixPost.token classification destination sourceRoom childRun
  have context := (reader_machine_entry_context pre).1
  have branchPostCaller : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (AssemblyReader.allocState tailState head tail) child actual next (.cell tailState.eval.data.next) := by
    simpa only [context] using branchPost
  have fullPost := get_list_reader_prefix_return_transport prefixPost branchPostCaller whole.resources.stackUpper
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents := by
    simpa only [branchEventsExact,List.append_assoc] using eventOrder
  exact ⟨fullPost,finalSpare,eventsExact,worldExact,bios_until_steps original,bios_until_raw original⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_list_cons_observed_prefix
#print axioms SectorLisp.X86.get_list_object_boundary_until_call
#print axioms SectorLisp.X86.get_list_tail_boundary_until_call
#print axioms SectorLisp.X86.reader_list_cons_branch_observed
#print axioms SectorLisp.X86.reader_list_cons_stack_observed_goal
