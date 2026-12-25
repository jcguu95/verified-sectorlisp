import SectorLisp.X86.GetListTokenFirstStop
import SectorLisp.X86.GetListTokenCallerFrames
import SectorLisp.X86.GetListTokenDispatchBridge
import SectorLisp.X86.GetTokenProcedureEvents

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The complete reader state after GetList's CALL/scan/return/close-dispatch.
The entry is selected by the computed token, while SP and higher caller words
are restored to their original288 values. This is an executable prefix post;
it makes no claim of a complete list result or first-caller-return boundary. -/
structure GetListReaderPrefixPost (reader : AssemblyReader.ReaderState)
    (before middle : State) (after : BiosWorld) (result : TokenScanResult) : Prop where
  representation : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) middle after
  code : RuntimeCodeLoaded middle
  entry : middle.ip=if result.token=[41] then 371 else 295
  token : ScratchTokenRep middle (32768+4*reader.eval.data.next) result.token
  stack : middle.regs .sp=before.regs .sp
  segments : middle.segments=before.segments
  direction : middle.flags.direction=before.flags.direction
  interrupt : middle.flags.interrupt=before.flags.interrupt
  trap : middle.flags.trap=before.flags.trap
  bx : middle.regs .bx=before.regs .bx
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord middle .ss offset=loadWord before .ss offset

/-- Computed scanner success and independent finite BIOS supply construct the
actual288 prefix and derive its complete reader representation and exact scan
I/O events. Both closing and nonclosing tokens are admitted; no selected target,
intermediate successful machine post or scanner event trace is a premise. -/
theorem get_list_reader_prefix_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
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
      GetListReaderPrefixPost reader before middle after result := by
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
  obtain ⟨computed,computedScan,actualSteps,actualBios,actualPost,represented,trace,actualNonempty⟩ :=
    get_token_procedure_reader_backward assumptions calledRep prepared.code prepared.entry room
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
  exact ⟨_,_,after,bios_execution_steps whole,whole,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_reader_prefix_forward
