import SectorLisp.X86.GetListReaderPrefix
import SectorLisp.X86.GetTokenReaderSpareBytes
import SectorLisp.X86.ReaderCallSpareBytes
import SectorLisp.X86.GetTokenProcedureCharacter
import SectorLisp.X86.GetListTokenFirstStop
import SectorLisp.X86.GetListTokenCallerFrames
import SectorLisp.X86.GetListTokenDispatchBridge
import SectorLisp.X86.GetTokenProcedureEvents

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Construct one genuine288 CALL/scanner/close-dispatch prefix with token
classification/extent, complete reader/caller frames and the remaining spare
interval. The same first-stop scan and real suffix derive every result; neither
post-scan zero RAM nor an independently chosen successful prefix is supplied.
Both closing and nonclosing tokens remain admitted. -/
theorem get_list_reader_spare_prefix_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {limit : Nat}
    (spare : ReaderSpareBytes before reader.finish limit)
    (separate : limit<(before.regs .sp).toNat-10)
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld),
      ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      0<result.token.length ∧ ReaderSpareBytes middle reader.finish limit := by
  have prepared := get_list_token_entry_resources rep.evaluation rep.symbols code entry forward cs es ss
    lower upper fields tableSeparate zero world
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,←rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,scanRun,suffixRun,tokenSteps,tokenBios,tokenPost,
      returnedIp,returnedStack,nonempty,lastKey⟩ :=
    get_list_token_first_stop_forward prepared supply room machineObserved
  have calledRep : AssemblyReaderRep reader (getListTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans rep.pending,rep.environment⟩
  have calledSpare : ReaderSpareBytes (getListTokenCall before) reader.finish limit :=
    get_list_token_call_spare_bytes spare rep.evaluation.heap.ds cs ss (by omega) upper (by omega)
  have calledSeparate : limit<((getListTokenCall before).regs .sp).toNat-8 := by
    rw [prepared.stackNat]
    omega
  obtain ⟨computed,computedScan,actualSteps,actualBios,actualPost,represented,trace,actualNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare calledSeparate assumptions calledRep prepared.code prepared.entry room
      prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanRun suffixRun
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have callRegs := get_list_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have contextSame : tokenReaderContext (getListTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,callBx]
  rw [contextSame] at represented trace
  have calledObserved : scanToken (readByteReg (getListTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact machineObserved
  have dispatch := get_list_token_dispatch_execution assumptions prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanRun calledObserved tokenPost prepared.caller
  have branch := dispatch.2.2.1
  have middleRep : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (getListDispatch (getTokenReturn stopped)) after :=
    ⟨get_list_dispatch_eval_memory represented.evaluation branch.frame,branch.symbols,branch.pending,represented.environment⟩
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    have unchanged : loadWord (getListDispatch (getTokenReturn stopped)) .ss offset=
        loadWord (getTokenReturn stopped) .ss offset := by
      simp only [loadWord,branch.frame.memory,branch.frame.segments]
    exact unchanged.trans (get_list_token_return_caller_word tokenPost entry ss lower upper above bounded)
  have post : GetListReaderPrefixPost reader before (getListDispatch (getTokenReturn stopped)) after result :=
    ⟨middleRep,branch.code,branch.entry,branch.token,
      (congrFun branch.frame.registers .sp).trans returnedStack,
      branch.frame.segments.trans (tokenPost.segments.trans callRegs.2.2.1),
      branch.frame.direction.trans (tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2)),
      branch.frame.interrupt.trans (tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2)),
      branch.frame.trap.trans (tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2)),
      (congrFun branch.frame.registers .bx).trans
        ((tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx),caller⟩
  have whole : BiosExecution (1+count+3+2) before (getListDispatch (getTokenReturn stopped)) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    rw [←trace]
    simpa only [List.append_nil] using bios_execution_append tokenBios dispatch.2.1
  have opening := (get_token_procedure_character assumptions prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanRun calledObserved tokenPost).2
  have classification : readByteReg (getListDispatch (getTokenReturn stopped)) .al=40 ↔ result.token=[40] := by
    simpa only [readByteReg,branch.frame.registers] using opening
  have destination : ((getListDispatch (getTokenReturn stopped)).regs .di).toNat=
      32768+4*reader.eval.data.next+result.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have middleSpare : ReaderSpareBytes (getListDispatch (getTokenReturn stopped)) reader.finish limit := by
    refine ⟨returnedSpare.ordered,returnedSpare.bounded,?_⟩
    intro offset above below
    rw [branch.frame.memory,branch.frame.segments]
    exact returnedSpare.bytes offset above below
  exact ⟨_,_,after,bios_execution_steps whole,whole,post,classification,destination,nonempty,middleSpare⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_reader_spare_prefix_forward
