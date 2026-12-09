import SectorLisp.X86.AdmittedGetListCurrentKernelCheck
import SectorLisp.X86.AdmittedTokenCurrentKernelCheck
import SectorLisp.X86.TokenScanDelimiter
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.BiosFirmwareWitness
import SectorLisp.X86.PrintCharacterBios
import SectorLisp.X86.PutCharTraceHeads
import SectorLisp.X86.GetTokenEchoPost
import SectorLisp.X86.PutCharProcedureFrames
import SectorLisp.X86.GetTokenLoopLowerFrame
import SectorLisp.X86.TokenIterationEvents
import SectorLisp.X86.GetTokenScanForward
import SectorLisp.X86.GetTokenProcedureLowerFrame
import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.GetListDispatch
import SectorLisp.X86.AdmittedReaderWorldKernelCheck
import SectorLisp.X86.GetListReaderPrefix
import SectorLisp.X86.GetListTokenCallSite
import SectorLisp.X86.ReaderTokenSourceResources
import SectorLisp.X86.AdmittedReaderTokenSpareKernelCheck
import SectorLisp.X86.GetListNilWholeExecution
import SectorLisp.X86.GetListReaderPrefixReturn
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.AdmittedSpCutKernelCheck
import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetListObjectCallSite
import SectorLisp.X86.GetListTailPrelude
import SectorLisp.X86.GetListCons
import SectorLisp.X86.AdmittedEvlisConsKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.GetListConsWholeExecution
import SectorLisp.X86.GetObjectReaderPrefixReturn
import SectorLisp.X86.GetObjectTokenCallSite
import SectorLisp.X86.GetObjectTokenEntryResources
import SectorLisp.X86.AdmittedInternOriginalResourcesKernelCheck
import SectorLisp.X86.GetObjectListWholeEntry
import SectorLisp.AssemblyReadStack




namespace SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderWorldCurrentDraft FirmwareAdmittedCpuChoicesHeadDraft
open FirmwareAdmittedTokenEntryParentObservedDraft FirmwareAdmittedGetListDispatchObservedDraft

/- NONIMPORT / SOURCE_ONLY. Current TokenCurrent and the three complete-prefix
companions, the native actual CALL288 ingredients, and dispatchObserved70 must be
loaded exactly once. No future module import or qualification is claimed. -/
theorem admitted_get_list_full_original_parent_observed_prefix_head_fields
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {before out : State} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=288) (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+7+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListDispatch (getTokenReturn stopped)) out middleWorld after tailEvents ∧
      GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result ∧
      Compatible (getListDispatch (getTokenReturn stopped)) middleWorld ∧
      (∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
        point.toNat<31744+((before.regs .sp).toNat-10) →
        (getListDispatch (getTokenReturn stopped)).memory point=before.memory point) ∧
      (readByteReg (getListDispatch (getTokenReturn stopped)) .al=40 ↔ result.token=[40]) ∧
      ((getListDispatch (getTokenReturn stopped)).regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
  have active : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨callAux,calledCount,callCost,callFrame,callTail⟩ :=
    admitted_until_cpu_choices_head (get_list_token_call_step code entry) active run
  change OutsideInterpreterWriteFrame before (getListTokenCall before) at callFrame
  change AdmittedBiosUntil Protected
    (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
    calledCount (getListTokenCall before) out world after events at callTail
  have callStep : RuntimeCore.Step before (getListTokenCall before) :=
    ⟨callAux,get_list_token_call_step code entry callAux⟩
  have prepared := get_list_token_entry_resources rep.evaluation rep.symbols code entry forward
    cs es ss lower upper fields tableSeparate zero world
  have callPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      1 before (getListTokenCall before) world world [] :=
    .cpu active callStep callFrame (.zero _ _)
  have calledCompatible := transport.cpu initial callStep callFrame
  have callRegs := get_list_token_call_registers before
  have calledStack : (getListTokenCall before).regs .sp=before.regs .sp-2 := callRegs.1
  obtain ⟨result,scanCount,returnedCount,stopped,middleWorld,scanEvents,tailEvents,
      tokenCost,eventOrder,computed,scanUntil,scanPrefix,tokenTail,tokenPost,
      nonempty,lastKey,trace,returnedStack,tokenFrame,returnedCompatible,returnArch,
      leftClass,rightClass,tokenPrefix⟩ :=
    admitted_token_entry_full_parent_observed_scan_return_complete_prefix (original := before)
      transport prepared.representation prepared.symbols prepared.code prepared.entry room
      prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero calledStack calledCompatible callTail
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    simpa only [prepared.pending] using computed
  have observed : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [rep.pending,←rep.environment] at machineObserved
    exact machineObserved
  have contextSame : tokenReaderContext (getListTokenCall before)=tokenReaderContext before := by
    unfold tokenReaderContext
    simp only [readByteReg,byteRegWord,byteRegHigh,callRegs.2.1 .bx (by decide)]
  have canonicalTrace : scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    unfold AssemblyReader.scanEvents
    rw [rep.environment,←contextSame]
    exact trace
  have tokenWhole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+5) before (getTokenReturn stopped) world middleWorld scanEvents := by
    simpa only [List.nil_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      callPrefix.append_prefix tokenPrefix
  have represented := assembly_reader_scan_return_original_world_rep rep observed tokenPost
    (admitted_prefix_actual_bios tokenWhole) canonicalTrace
  have returnedIp : (getTokenReturn stopped).ip=291 := tokenPost.returned.trans prepared.caller
  obtain ⟨remaining,dispatchCost,tail,dispatchPrefix,dispatchCode,frame,compatible⟩ :=
    admitted_get_list_dispatch_two_parent_suffix (original := before) transport tokenPost.code
      returnedIp returnedStack returnedCompatible tokenTail
  have branch := get_list_token_dispatch_post tokenPost rightClass frame dispatchCode
  have middleRep : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getListDispatch (getTokenReturn stopped)) middleWorld :=
    ⟨get_list_dispatch_eval_memory represented.evaluation frame,branch.symbols,branch.pending,represented.environment⟩
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have unchanged : loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=
        loadWord (getTokenReturn stopped) .ss offset := by
      simp only [loadWord,frame.memory,frame.segments]
    exact unchanged.trans (get_list_token_return_caller_word tokenPost entry ss lower upper above bound)
  have post : GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result :=
    ⟨middleRep,dispatchCode,branch.entry,branch.token,
      (congrFun frame.registers .sp).trans returnedStack,
      frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (callRegs.2.1 .bx (by decide))),caller⟩
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents := by
    simpa only [List.append_nil,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      tokenWhole.append_prefix dispatchPrefix
  have lowFrame : ∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
      point.toNat<31744+((before.regs .sp).toNat-10) →
      (getListDispatch (getTokenReturn stopped)).memory point=before.memory point := by
    intro point bootLow bootHigh below
    have calledProtection : TokenLowerProtected (getListTokenCall before) point := by
      refine ⟨bootLow,bootHigh,?_⟩
      rw [prepared.stackNat]
      omega
    have callFrame := get_list_token_call_byte_frame entry ss (by omega) upper
      (point := point) (Or.inl (by omega))
    exact (congrFun frame.memory point).trans ((tokenFrame point calledProtection).trans callFrame)
  have opening : readByteReg (getListDispatch (getTokenReturn stopped)) .al=40 ↔ result.token=[40] := by
    simpa only [readByteReg,frame.registers] using leftClass
  have destination : ((getListDispatch (getTokenReturn stopped)).regs .di).toNat=
      32768+4*reader.eval.data.next+result.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,
    by omega,eventOrder,observed,canonicalTrace,whole,tail,post,compatible,lowFrame,opening,destination⟩

end SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListFullObservedPrefixDraft.admitted_get_list_full_original_parent_observed_prefix_head_fields


namespace SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGetListFullObservedPrefixDraft FirmwareAdmittedReadTokenSparePostDraft

/- NONIMPORT / SOURCE_ONLY. Consume the actual full prefix; all scanner bounds
come from the original ListStack/ReaderResources indices. -/
theorem admitted_get_list_whole_resources_original_observed_prefix_head_fields
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {before out : State}
    {budget limit count : Nat} {value : Ptr} {semanticEvents events : List BiosEvent}
    {world after : BiosWorld}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value semanticEvents budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (spare : ReaderSpareBytes before reader.finish limit)
    (limitFloor : limit<(before.regs .sp).toNat-budget)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=288) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped middleWorld scanEvents tailEvents,
      count=scanCount+7+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (scanCount+7) before (getListDispatch (getTokenReturn stopped)) world middleWorld scanEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getListDispatch (getTokenReturn stopped)) out middleWorld after tailEvents ∧
      GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) middleWorld result ∧
      ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit ∧
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output ((getListDispatch (getTokenReturn stopped)).regs .sp).toNat budget ∧
      Compatible (getListDispatch (getTokenReturn stopped)) middleWorld ∧
      (readByteReg (getListDispatch (getTokenReturn stopped)) .al=40 ↔ result.token=[40]) ∧
      ((getListDispatch (getTokenReturn stopped)).regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
  have semantic := AssemblyReader.list_stack_semantics certificate
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
      observed,trace,actualPrefix,tail,post,compatible,lowFrame,opening,destination⟩ :=
    admitted_get_list_full_original_parent_observed_prefix_head_fields transport rep code entry room forward cs es ss
      input.lower input.upper input.fields input.table zero initial run
  have preserved : ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit :=
    read_token_return_original_spare_bytes spare post.segments rep.evaluation.heap.ds (by omega) lowFrame
  have continuation := AssemblyReader.reader_resources_scan (context := tokenReaderContext before)
    observed resources (Nat.le_refl budget)
  have currentResources : AssemblyReader.ReaderResources
      (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output ((getListDispatch (getTokenReturn stopped)).regs .sp).toNat budget := by
    simpa only [post.stack] using continuation
  exact ⟨result,scanCount,remaining,stopped,middleWorld,scanEvents,tailEvents,cost,eventOrder,
    observed,trace,actualPrefix,tail,post,preserved,currentResources,compatible,opening,destination⟩

end SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListResourceObservedPrefixDraft.admitted_get_list_whole_resources_original_observed_prefix_head_fields


namespace SectorLisp.X86.FirmwareAdmittedGetListConsConstructorObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedGetListResourceObservedPrefixDraft
open FirmwareAdmittedGetListConsWholeObservedDraft

/-- Original nonclosing ListStack constructor. Scanner and both recursive
returns are cut from the same parent trace. Uniform child IHs remain explicit;
no firmware availability, completed child trace or desired endpoint is input. -/
theorem admitted_reader_list_cons_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader headState tailState : AssemblyReader.ReaderState} {result : TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (headIH : AdmittedReaderObjectObservedGoal Compatible Protected result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState limit headBudget head headEvents)
    (tailIH : AdmittedReaderListObservedGoal Compatible Protected headState tailState
      limit tailBudget tail tailEvents) :
    AdmittedReaderListObservedGoal Compatible Protected reader
      (AssemblyReader.allocState tailState head tail) limit
      (AssemblyReader.listStackBudget headBudget tailBudget) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents) := by
  intro before world whole spare pre initial count actual next actualEvents original
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have certificate : AssemblyReader.ListStack (tokenReaderContext before) reader
      (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents)
      (AssemblyReader.listStackBudget headBudget tailBudget) := by
    simpa only [context] using
      AssemblyReader.ListStack.cons observedScan nonclosing headCertificate tailCertificate
  obtain ⟨computed,scanCount,remaining,stopped,scanWorld,scanEvents,branchEvents,
      cost,eventOrder,computedScan,trace,actualPrefix,callerTail,prefixPost,childSpare,
      currentResources,childCompatible,classification,destination⟩ :=
    admitted_get_list_whole_resources_original_observed_prefix_head_fields transport certificate
      whole.resources spare whole.names.limitFloor pre.representation pre.code pre.entry
      pre.forward pre.cs pre.es pre.ss zero initial original
  have same : computed=result := Option.some.inj (computedScan.symm.trans observedScan)
  subst computed
  let child := getListDispatch (getTokenReturn stopped)
  have notClosing : ¬result.token=[BitVec.ofNat 8 41] := by
    simpa using nonclosing
  have childPre : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      child scanWorld 295 :=
    ⟨(by simpa only [context] using prefixPost.representation),prefixPost.code,
      (by
        change (getListDispatch (getTokenReturn stopped)).ip=295
        have target := prefixPost.entry
        rw [if_neg nonclosing] at target
        exact target),
      prefixPost.direction.trans pre.forward,(congrFun prefixPost.segments .cs).trans pre.cs,
      (congrFun prefixPost.segments .es).trans pre.es,(congrFun prefixPost.segments .ss).trans pre.ss,
      prefixPost.bx.trans pre.bx⟩
  have childWhole : AssemblyReader.ReaderWholeResources
      (AssemblyReader.scanState readerMachineContext reader result)
      (AssemblyReader.allocState tailState head tail) (child.regs .sp).toNat
      (AssemblyReader.listStackBudget headBudget tailBudget) limit := by
    rw [prefixPost.stack]
    exact AssemblyReader.reader_whole_resources_scan observedScan whole (Nat.le_refl _)
  have semantic := AssemblyReader.ReadList.cons observedScan nonclosing
    (AssemblyReader.object_stack_semantics headCertificate) (AssemblyReader.list_stack_semantics tailCertificate)
  have heap := AssemblyReader.read_list_heap_frame semantic
  have sourceRoom : 32768+4*reader.eval.data.next+result.token.length+1<65536 :=
    reader_scan_token_source_room observedScan heap.1 whole.resources
  have childRun : AdmittedBiosUntil Protected
      (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual scanWorld next branchEvents := by
    simpa only [child,prefixPost.stack] using callerTail
  obtain ⟨branchPost,finalSpare,branchEventsExact,worldExact,branchCpu,branchBios,compatible⟩ :=
    admitted_get_list_cons_original_whole_observed transport headCertificate tailCertificate
      childWhole childSpare childPre prefixPost.token classification destination sourceRoom
      headIH tailIH childCompatible childRun
  have branchPostCaller : ReaderProcedurePost
      (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (AssemblyReader.allocState tailState head tail) child actual next (.cell tailState.eval.data.next) := by
    simpa only [context] using branchPost
  have fullPost := get_list_reader_prefix_return_transport prefixPost branchPostCaller whole.resources.stackUpper
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents := by
    rw [eventOrder,trace,branchEventsExact]
    simp only [context,List.append_assoc]
  have models := admitted_until_actual_models original
  exact ⟨fullPost,finalSpare,eventsExact,worldExact,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGetListConsConstructorObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGetListConsConstructorObservedDraft.admitted_reader_list_cons_original_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedReadTokenParentObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCpuChoicesHeadDraft FirmwareAdmittedTokenEntryParentObservedDraft

/- SOURCE_ONLY / UNCOMPILED. This is the genuine next READ boundary:
actual CALL182, actual Token86 scan/return, full original Object185 prefix
post and the unchanged parent Until suffix. World and AL40 classification
are derived; no token result, firmware environment or successful child is input. -/
theorem admitted_read_token_original_parent_observed_prefix_post
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10)
    (zero : readByteReg before .bh=0) (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (result : TokenScanResult), ∃ scanCount remaining stopped scanWorld scanEvents tailEvents,
      count=scanCount+5+remaining ∧ events=scanEvents++tailEvents ∧
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result ∧
      GetObjectReaderPrefixPost reader before (getTokenReturn stopped) scanWorld result ∧
      AdmittedBiosUntil Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (getTokenReturn stopped) out scanWorld after tailEvents ∧
      AdmittedBiosUntil Protected (fun current => current.ip=118)
        (2+scanCount) before stopped world scanWorld scanEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (2+scanCount) before stopped world scanWorld scanEvents ∧
      (∀ point : Address, 31744≤point.toNat ∧ point.toNat<97280 ∧
        point.toNat<31744+((before.regs .sp).toNat-10) →
        (getTokenReturn stopped).memory point=before.memory point) ∧
      Compatible (getTokenReturn stopped) scanWorld := by
  have active : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := by omega
  obtain ⟨auxiliary,firstCount,firstCost,firstFrame,firstTail⟩ :=
    admitted_until_cpu_choices_head (get_object_token_call_step code entry) active run
  have fixed : RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 before=
      getObjectTokenCall before := rfl
  rw [fixed] at firstFrame firstTail
  have callStep : RuntimeCore.Step before (getObjectTokenCall before) :=
    ⟨auxiliary,by simpa only [fixed] using get_object_token_call_step code entry auxiliary⟩
  have calledCompatible := transport.cpu initial callStep firstFrame
  have prepared := get_object_token_entry_resources rep.evaluation rep.symbols code entry
    forward cs es ss lower upper fields tableSeparate zero world
  have regs := get_object_token_call_registers before
  obtain ⟨result,scanCount,remaining,stopped,scanWorld,scanEvents,tailEvents,cost,eventOrder,
      computed,scanUntil,parentPrefix,tail,tokenPost,nonempty,lastKey,scanTrace,
      returnedStack,lowFrame,compatible,returnSteps,classification⟩ :=
    admitted_token_entry_full_parent_observed_scan_return transport
      prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward
      prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields
      prepared.tableSeparate prepared.zero regs.1 calledCompatible firstTail
  rw [prepared.pending] at computed
  have semanticComputed : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [←rep.pending,rep.environment]
    exact computed
  have contextSame : tokenReaderContext (getObjectTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,regs.2.1 .bx (by decide)]
  rw [contextSame] at scanTrace
  have semanticTrace : scanEvents=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    simpa only [AssemblyReader.scanEvents,rep.environment] using scanTrace
  have replay : observeBiosEvents world scanEvents=
      some (AssemblyReader.scanState (tokenReaderContext before) reader result).eval.world := by
    rw [semanticTrace,←rep.environment]
    exact AssemblyReader.scan_state_observed semanticComputed
  have worldSame : scanWorld=(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.world :=
    Option.some.inj ((bios_execution_observed (admitted_until_actual_models scanUntil).1).symm.trans replay)
  have represented : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getTokenReturn stopped) scanWorld :=
    ⟨⟨tokenPost.representation.heap,tokenPost.representation.atomic,tokenPost.representation.cache⟩,
      tokenPost.symbols,tokenPost.pending,worldSame.symm⟩
  have returnedEntry : (getTokenReturn stopped).ip=185 := tokenPost.returned.trans prepared.caller
  have destination : ((getTokenReturn stopped).regs .di).toNat=
      32768+4*reader.eval.data.next+result.token.length := by
    rw [tokenPost.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := tokenPost.tokenRep.bound
    omega
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact get_object_token_return_caller_word tokenPost entry ss lower upper above bounded
  have fullPost : GetObjectReaderPrefixPost reader before (getTokenReturn stopped) scanWorld result :=
    ⟨represented,tokenPost.code,returnedEntry,tokenPost.tokenRep,classification,destination,nonempty,
      returnedStack,tokenPost.segments.trans regs.2.2.1,
      tokenPost.direction.trans (congrArg (fun flags => flags.direction) regs.2.2.2),
      tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) regs.2.2.2),
      tokenPost.trap.trans (congrArg (fun flags => flags.trap) regs.2.2.2),
      (tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans (regs.2.1 .bx (by decide)),caller⟩
  have scanner : AdmittedBiosUntil Protected (fun current => current.ip=118)
      ((1+scanCount)+1) before stopped world scanWorld scanEvents :=
    .cpu (by rw [entry]; decide) callStep firstFrame scanUntil
  have guarded : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      ((1+scanCount)+1) before stopped world scanWorld scanEvents :=
    .cpu active callStep firstFrame parentPrefix
  have index : (1+scanCount)+1=2+scanCount := by omega
  rw [index] at scanner guarded
  have frame : ∀ point : Address, 31744≤point.toNat ∧ point.toNat<97280 ∧
      point.toNat<31744+((before.regs .sp).toNat-10) →
      (getTokenReturn stopped).memory point=before.memory point := by
    intro point protection
    have calledProtection : TokenLowerProtected (getObjectTokenCall before) point := by
      unfold TokenLowerProtected
      rw [prepared.stackNat]
      exact ⟨protection.1,protection.2.1,by have below := protection.2.2; omega⟩
    have savedFrame := get_object_token_call_byte_frame entry ss
      (Nat.le_trans (by decide : 514≤522) lower) upper
      (point := point) (Or.inl (by have below := protection.2.2; omega))
    exact (lowFrame point calledProtection).trans savedFrame
  exact ⟨result,scanCount,remaining,stopped,scanWorld,scanEvents,tailEvents,
    by omega,eventOrder,semanticComputed,semanticTrace,fullPost,tail,scanner,guarded,frame,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReadTokenParentObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenParentObservedDraft.admitted_read_token_original_parent_observed_prefix_post


namespace SectorLisp.X86.FirmwareAdmittedReaderReadTokenObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedReadTokenParentObservedDraft
open FirmwareAdmittedReadTokenSparePostDraft

/-- ReadStack.token consumes its actual full scanner-return prefix and uniform
Object IH. Original whole resources derive all scanner bounds and spare RAM;
no firmware environment, scanner endpoint or successful Object trace is input. -/
theorem admitted_reader_read_token_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {limit objectBudget : Nat} {value : Ptr} {objectEvents : List BiosEvent}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (objectCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value objectEvents objectBudget)
    (objectIH : AdmittedReaderObjectObservedGoal Compatible Protected result.token
      (AssemblyReader.scanState readerMachineContext reader result) output limit objectBudget value objectEvents) :
    AdmittedReaderReadObservedGoal Compatible Protected reader output limit
      (AssemblyReader.readStackBudget objectBudget) value
      (AssemblyReader.scanEvents readerMachineContext reader result++objectEvents) := by
  intro before world whole spare pre initial count actual next actualEvents original
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have certificate := AssemblyReader.ReadStack.token observedScan objectCertificate
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤AssemblyReader.readStackBudget objectBudget at allowance
  have resources := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by omega)
  have room : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [pre.representation.environment] using resources.scratch
  obtain ⟨computed,scanCount,remaining,stopped,scanWorld,scanEvents,tailEvents,cost,eventOrder,
      computedScan,trace,scannerPost,tail,scannerUntil,scannerPrefix,lowFrame,compatible⟩ :=
    admitted_read_token_original_parent_observed_prefix_post transport pre.representation pre.code pre.entry
      room pre.forward pre.cs pre.es pre.ss resources.lower resources.upper resources.fields resources.table
      zero initial original
  have same : computed=result := Option.some.inj (computedScan.symm.trans observedScan)
  subst computed
  let child := getTokenReturn stopped
  have childMachine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      child scanWorld 185 :=
    ⟨(by simpa only [context] using scannerPost.representation),scannerPost.code,scannerPost.entry,
      scannerPost.direction.trans pre.forward,(congrFun scannerPost.segments .cs).trans pre.cs,
      (congrFun scannerPost.segments .es).trans pre.es,(congrFun scannerPost.segments .ss).trans pre.ss,
      scannerPost.bx.trans pre.bx⟩
  have sourceRoom : 32768+4*reader.eval.data.next+result.token.length+1<65536 :=
    reader_scan_token_source_room observedScan heap.1 whole.resources
  have objectEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      child scanWorld result.token :=
    ⟨childMachine,scannerPost.token,scannerPost.destination,scannerPost.classification,sourceRoom⟩
  have objectWhole : AssemblyReader.ReaderWholeResources
      (AssemblyReader.scanState readerMachineContext reader result) output
      (child.regs .sp).toNat objectBudget limit := by
    rw [scannerPost.stack]
    exact AssemblyReader.reader_whole_resources_scan observedScan whole (Nat.le_max_right _ _)
  have preserved : ReaderSpareBytes child reader.finish limit :=
    read_token_return_original_spare_bytes spare scannerPost.segments pre.representation.evaluation.heap.ds
      (by have floor := whole.names.limitFloor; omega)
      (fun point lo hi below => lowFrame point ⟨lo,hi,below⟩)
  have childRun : AdmittedBiosUntil Protected
      (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual scanWorld next tailEvents := by
    simpa only [child, scannerPost.stack] using tail
  obtain ⟨objectPost,finalSpare,eventSame,worldSame,objectCpu,objectBios,lastCompatible⟩ :=
    objectIH child scanWorld objectWhole preserved objectEntry compatible remaining actual next tailEvents childRun
  have objectPostCaller : ReaderProcedurePost
      (AssemblyReader.scanState (tokenReaderContext before) reader result) output child actual next value := by
    simpa only [context] using objectPost
  have fullPost := get_object_reader_prefix_return_transport scannerPost objectPostCaller whole.resources.stackUpper
  have eventsExact : actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++objectEvents := by
    rw [eventOrder,trace,eventSame]
    simp only [context]
  have models := admitted_until_actual_models original
  exact ⟨fullPost,finalSpare,eventsExact,worldSame,models.2,models.1,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderReadTokenObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderReadTokenObservedDraft.admitted_reader_read_token_original_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedReaderListNilObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedGetListClosingObservedDraft

/-- ListStack.nil uses the actual native closing path, retaining the complete
original List observed motive and its world/events/spare/Compatible fields. -/
theorem admitted_reader_list_nil_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult} {limit : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (closing : result.token=[41]) :
    AdmittedReaderListObservedGoal Compatible Protected reader
      (AssemblyReader.scanState readerMachineContext reader result) limit AssemblyReader.localStackAllowance
      (.atom 0) (AssemblyReader.scanEvents readerMachineContext reader result) := by
  intro before world whole spare pre initial count actual next actualEvents original
  have context := (reader_machine_entry_context pre).1
  have certificate : AssemblyReader.ListStack (tokenReaderContext before) reader
      (AssemblyReader.scanState readerMachineContext reader result) (.atom 0)
      (AssemblyReader.scanEvents readerMachineContext reader result) AssemblyReader.localStackAllowance := by
    simpa only [context] using AssemblyReader.ListStack.nil observed closing
  obtain ⟨computed,scanCount,stopped,auxiliary,cost,eventSame,endpoint,post,preserved,compatible⟩ :=
    admitted_get_list_closing_original_whole_resource_parent_return transport certificate whole spare
      pre.representation pre.code pre.entry pre.forward pre.cs pre.es pre.ss
      (reader_machine_entry_context pre).2 initial original
  have models := admitted_until_actual_models original
  exact ⟨post,preserved,eventSame,post.representation.environment.symm,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderListNilObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderListNilObservedDraft.admitted_reader_list_nil_original_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedReaderObjectAtomObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedGetObjectAtomSpareObservedDraft

/-- The original atomic ObjectStack constructor derives every Intern resource
from its whole entry. The actual native Intern provider supplies the same trace
post and spare; no completed Intern execution is a premise. -/
theorem admitted_reader_object_atom_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader : AssemblyReader.ReaderState} {token : List Byte} {limit : Nat}
    (different : token≠[40]) (nonempty : token≠[]) :
    AdmittedReaderObjectObservedGoal Compatible Protected token reader (AssemblyReader.internState reader token)
      limit AssemblyReader.localStackAllowance (.atom (internName token reader.records reader.finish).symbol) [] := by
  intro before world whole spare pre initial count actual next actualEvents original
  have separate : limit<(before.regs .sp).toNat-2 := by
    have floor := whole.names.limitFloor
    change limit<(before.regs .sp).toNat-16 at floor
    omega
  obtain ⟨worldEq,eventEq,semantic,post,preserved,compatible⟩ :=
    admitted_get_object_atom_original_resources_parent_return (context := readerMachineContext) whole.resources (Nat.le_refl _)
      spare separate whole.names.within pre.sourceRoom whole.names.codeLower whole.names.fieldsBefore
      pre.machine.representation pre.token nonempty pre.destination pre.classification different
      pre.machine.code pre.machine.entry pre.machine.es pre.machine.forward
      (reader_machine_entry_context pre.machine).2 pre.machine.cs pre.machine.ss
      transport initial original
  have models := admitted_until_actual_models original
  exact ⟨post,preserved,eventEq,post.representation.environment.symm,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderObjectAtomObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderObjectAtomObservedDraft.admitted_reader_object_atom_original_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedReaderObjectListObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedReadDispatchObservedDraft

/-- ObjectStack.list consumes its uniform List IH on the actual two-head SAME
suffix. Complete caller post, spare, events and world are retained. -/
theorem admitted_reader_object_list_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {reader output : AssemblyReader.ReaderState} {limit budget : Nat}
    {value : Ptr} {events : List BiosEvent}
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (listIH : AdmittedReaderListObservedGoal Compatible Protected reader output limit budget value events) :
    AdmittedReaderObjectObservedGoal Compatible Protected [40] reader output limit budget value events := by
  intro before world whole spare pre initial count actual next actualEvents original
  obtain ⟨remaining,cost,actualPrefix,tail,loaded,frame,stack,compatible,steps⟩ :=
    admitted_read_dispatch_two_parent_suffix transport pre.machine.code pre.machine.entry rfl initial original
  have opening : readByteReg before .al=BitVec.ofNat 8 40 :=
    (pre.classification.mpr rfl).trans (by decide)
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
  have childRun : AdmittedBiosUntil Protected
      (fun current => ((getObjectDispatch before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (getObjectDispatch before) actual world next actualEvents := by
    simpa only [stack] using tail
  obtain ⟨childPost,finalSpare,eventSame,worldSame,childCpu,childBios,lastCompatible⟩ :=
    listIH (getObjectDispatch before) world childWhole (get_object_dispatch_spare_bytes spare frame)
      childEntry compatible remaining actual next actualEvents childRun
  have post := get_object_dispatch_reader_post frame childPost
  have models := admitted_until_actual_models original
  exact ⟨post,finalSpare,eventSame,worldSame,models.2,models.1,lastCompatible⟩

end SectorLisp.X86.FirmwareAdmittedReaderObjectListObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderObjectListObservedDraft.admitted_reader_object_list_original_observed_goal


namespace SectorLisp.X86.FirmwareAdmittedReaderMutualObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedReaderObservedGoalsDraft FirmwareAdmittedReaderReadTokenObservedDraft
open FirmwareAdmittedReaderObjectAtomObservedDraft FirmwareAdmittedReaderObjectListObservedDraft
open FirmwareAdmittedReaderListNilObservedDraft FirmwareAdmittedGetListConsConstructorObservedDraft

/-- The five actual semantic constructors use exactly their mutual IHs.
All branch providers must be loaded from the current source chain; no firmware
availability or child-machine-success assumption replaces an induction branch. -/
macro "admitted_reader_observed_branches" transport:term : tactic => `(tactic| (
  next =>
    intro reader result output value events budget observed objectCertificate objectIH
    exact admitted_reader_read_token_original_observed_goal $transport observed objectCertificate objectIH
  next =>
    intro reader token different nonempty
    exact admitted_reader_object_atom_original_observed_goal $transport different nonempty
  next =>
    intro reader output value events budget listCertificate listIH
    exact admitted_reader_object_list_original_observed_goal $transport listCertificate listIH
  next =>
    intro reader result observed closing
    exact admitted_reader_list_nil_original_observed_goal $transport observed closing
  next =>
    intro reader result headState tailState head tail headEvents tailEvents headBudget tailBudget
      observed nonclosing headCertificate tailCertificate headIH tailIH
    exact admitted_reader_list_cons_original_observed_goal $transport observed nonclosing
      headCertificate tailCertificate headIH tailIH
))

/-- Three original finite resource motives, retaining every original post,
spare, event, world and count field and SAME initial/final compatibility.
This is a source proof, not a claim that the pending chain is remote host-qualified. -/
theorem admitted_reader_read_stack_original_observed_refinement
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ReadStack readerMachineContext input output value events budget) :
    AdmittedReaderReadObservedGoal Compatible Protected input output limit budget value events := by
  refine AssemblyReader.ReadStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReaderReadObservedGoal Compatible Protected input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => AdmittedReaderObjectObservedGoal Compatible Protected token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => AdmittedReaderListObservedGoal Compatible Protected input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_observed_branches transport

theorem admitted_reader_object_stack_original_observed_refinement
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {token : List Byte} {input output : AssemblyReader.ReaderState} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ObjectStack readerMachineContext token input output value events budget) :
    AdmittedReaderObjectObservedGoal Compatible Protected token input output limit budget value events := by
  refine AssemblyReader.ObjectStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReaderReadObservedGoal Compatible Protected input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => AdmittedReaderObjectObservedGoal Compatible Protected token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => AdmittedReaderListObservedGoal Compatible Protected input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_observed_branches transport

theorem admitted_reader_list_stack_original_observed_refinement
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext input output value events budget) :
    AdmittedReaderListObservedGoal Compatible Protected input output limit budget value events := by
  refine AssemblyReader.ListStack.rec
    (motive_1 := fun input output value events budget _ => AdmittedReaderReadObservedGoal Compatible Protected input output limit budget value events)
    (motive_2 := fun token input output value events budget _ => AdmittedReaderObjectObservedGoal Compatible Protected token input output limit budget value events)
    (motive_3 := fun input output value events budget _ => AdmittedReaderListObservedGoal Compatible Protected input output limit budget value events)
    ?_ ?_ ?_ ?_ ?_ certificate
  admitted_reader_observed_branches transport

end SectorLisp.X86.FirmwareAdmittedReaderMutualObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualObservedDraft.admitted_reader_read_stack_original_observed_refinement
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualObservedDraft.admitted_reader_object_stack_original_observed_refinement
#print axioms SectorLisp.X86.FirmwareAdmittedReaderMutualObservedDraft.admitted_reader_list_stack_original_observed_refinement
