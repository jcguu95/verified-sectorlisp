import SectorLisp.X86.GetObjectTokenFirstStop
import SectorLisp.X86.GetObjectTokenCallerFrames
import SectorLisp.X86.GetTokenProcedureEvents
import SectorLisp.X86.GetTokenProcedureCharacter

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full prepared reader state at185 after the actual182 CALL/GetToken/RET.
The AL opening classification and DI token extent are derived from that same
scan. SP and all original caller words are restored before object dispatch. -/
structure GetObjectReaderPrefixPost (reader : AssemblyReader.ReaderState)
    (before middle : State) (after : BiosWorld) (result : TokenScanResult) : Prop where
  representation : AssemblyReaderRep (AssemblyReader.scanState (tokenReaderContext before) reader result) middle after
  code : RuntimeCodeLoaded middle
  entry : middle.ip=185
  token : ScratchTokenRep middle (32768+4*reader.eval.data.next) result.token
  classification : readByteReg middle .al=40 ↔ result.token=[40]
  destination : (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length
  nonempty : 0<result.token.length
  stack : middle.regs .sp=before.regs .sp
  segments : middle.segments=before.segments
  direction : middle.flags.direction=before.flags.direction
  interrupt : middle.flags.interrupt=before.flags.interrupt
  trap : middle.flags.trap=before.flags.trap
  bx : middle.regs .bx=before.regs .bx
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord middle .ss offset=loadWord before .ss offset

/-- Computed semantic scanner success and independent supply/ABI construct the
actual182 prefix to185. Every prepared token relation, full RAM/name/world
representation and exact echo event trace is derived; no successful token
machine post, selected object branch or post-scan BIOS world is assumed. -/
theorem get_object_reader_prefix_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld), ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetObjectReaderPrefixPost reader before middle after result := by
  have prepared := get_object_token_entry_resources rep.evaluation rep.symbols code entry forward cs es ss
    lower upper fields tableSeparate zero world
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,←rep.environment]
    exact observed
  obtain ⟨count,stopped,after,events,scanRun,suffixRun,tokenSteps,tokenBios,tokenPost,
      returnedIp,returnedStack,nonempty,lastKey⟩ :=
    get_object_token_first_stop_forward prepared supply room machineObserved
  have calledRep : AssemblyReaderRep reader (getObjectTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans rep.pending,rep.environment⟩
  obtain ⟨computed,computedScan,actualSteps,actualBios,actualPost,represented,trace,actualNonempty⟩ :=
    get_token_procedure_reader_backward assumptions calledRep prepared.code prepared.entry room
      prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanRun suffixRun
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have callRegs := get_object_token_call_registers before
  have callBx := callRegs.2.1 .bx (by decide)
  have contextSame : tokenReaderContext (getObjectTokenCall before)=tokenReaderContext before := by
    simp only [tokenReaderContext,readByteReg,byteRegWord,byteRegHigh,callBx]
  rw [contextSame] at represented trace
  have calledObserved : scanToken (readByteReg (getObjectTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact machineObserved
  have opening := (get_token_procedure_character assumptions prepared.representation prepared.symbols
    prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
    prepared.fields prepared.tableSeparate scanRun calledObserved tokenPost).2
  have destination : ((getTokenReturn stopped).regs .di).toNat=32768+4*reader.eval.data.next+result.token.length := by
    rw [tokenPost.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := tokenPost.tokenRep.bound
    omega
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact get_object_token_return_caller_word tokenPost entry ss lower upper above bounded
  have post : GetObjectReaderPrefixPost reader before (getTokenReturn stopped) after result :=
    ⟨represented,tokenPost.code,returnedIp,tokenPost.tokenRep,opening,destination,nonempty,returnedStack,
      tokenPost.segments.trans callRegs.2.2.1,
      tokenPost.direction.trans (congrArg (fun flags => flags.direction) callRegs.2.2.2),
      tokenPost.interrupt.trans (congrArg (fun flags => flags.interrupt) callRegs.2.2.2),
      tokenPost.trap.trans (congrArg (fun flags => flags.trap) callRegs.2.2.2),
      (tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans callBx,caller⟩
  have whole : BiosExecution (1+count+3) before (getTokenReturn stopped) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    rw [←trace]
    exact tokenBios
  exact ⟨_,_,after,bios_execution_steps whole,whole,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_reader_prefix_forward
