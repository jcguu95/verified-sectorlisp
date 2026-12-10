import SectorLisp.X86.GetTokenEchoFrames
import SectorLisp.X86.PutCharSingle
import SectorLisp.X86.PutCharProcedureFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure GetTokenEchoSinglePost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=105
  representation : EvalMemoryRep (getTokenEchoState semantic before) out
  prefixRep : TokenPrefixRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  cache : out.regs .bp=before.regs .ax
  stack : out.regs .sp=before.regs .sp
  oldCharacter : readByteReg out .al=readByteReg before .dl
  newCharacter : readByteReg out .dl=readByteReg before .al
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- Complete non-CR GetToken echo100→105: actual BP cache assignment, CALL,
serviced PutChar and RET. The cache comes from original AX, while returned AL
is the old DL and new DL is the echoed original AL. Full token/table/heap/
caller frames use the real combined eight-byte CALL/INT save interval.
No successful echo state or machine IH is assumed; firmware/ABI are explicit. -/
theorem get_token_echo_single_execution {semantic : AssemblyLisp.EvalState} {st exited : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {image : Word} {firmwareCount : Nat} {request : TeletypeRequest} {world after : BiosWorld}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (notCr : readByteReg st .al ≠ BitVec.ofNat 8 13)
    (valid : FlagsImage (putCharRequestState (getTokenEchoCall st)).flags image)
    (firmware : ArchitectureCore.Steps firmwareCount
      (interruptData (putCharRequestState (getTokenEchoCall st)) (BitVec.ofNat 8 16) 2 image) exited)
    (returned : ArchitectureCore.decode (fetch exited)=some (.iret,1))
    (service : BiosService (interruptData (putCharRequestState (getTokenEchoCall st)) (BitVec.ofNat 8 16) 2 image)
      exited world after (.teletype request))
    (abi : PutCharFirmwareFrame (putCharRequestState (getTokenEchoCall st)) exited image) :
    ArchitectureCore.Steps (firmwareCount+9) st (putCharReturn (iretData exited)) ∧
      BiosExecution (firmwareCount+9) st (putCharReturn (iretData exited)) world after [.teletype request] ∧
      GetTokenEchoSinglePost semantic st (putCharReturn (iretData exited)) scratch token records finish := by
  have echo := get_token_echo_prelude_execution rep.heap code entry cs ss (by omega) upper world
  have echoRegs := get_token_echo_registers st
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have layout : InterruptLayout (getTokenEchoCall st) := by
    refine ⟨(congrFun echoRegs.2.2.2.1 .ss).trans ss,?_,?_⟩
    · rw [echoRegs.1,decrement]; omega
    · rw [echoRegs.1,decrement]; omega
  have echoAx : (getTokenEchoCall st).regs .ax=st.regs .ax := echoRegs.2.2.1 .ax (by decide) (by decide)
  have echoAl : readByteReg (getTokenEchoCall st) .al=readByteReg st .al := by
    change BitVec.ofNat 8 (((getTokenEchoCall st).regs .ax).toNat/1)=_
    rw [echoAx]
    rfl
  have echoNotCr : readByteReg (getTokenEchoCall st) .al ≠ BitVec.ofNat 8 13 := by rw [echoAl]; exact notCr
  have requestLayout : InterruptLayout (putCharRequestState (getTokenEchoCall st)) :=
    ⟨layout.ss,layout.lower,layout.upper⟩
  have proc := put_char_single_execution echo.2.2.2.1 echo.2.2.2.2.1
    ((congrFun echoRegs.2.2.2.1 .cs).trans cs) requestLayout echoNotCr valid firmware returned service abi
  have post := proc.2.2
  have frame : PutCharProcedureFrame (getTokenEchoCall st) (putCharReturn (iretData exited)) :=
    ⟨post.segments,post.registers,post.direction,post.interrupt,post.trap,post.bytes⟩
  have echoRep := get_token_echo_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have procFields : ∀ symbol car cdr, (getTokenEchoState semantic st).atomicFields symbol=some (car,cdr) →
      symbol+3<((getTokenEchoCall st).regs .sp).toNat-6 := by
    intro symbol car cdr defined
    change semantic.atomicFields symbol=some (car,cdr) at defined
    have extent := fields symbol car cdr defined
    rw [echoRegs.1,decrement]
    omega
  have fullRep := put_char_procedure_eval_memory echoRep layout frame procFields
  have echoPrefix := get_token_echo_prefix prefixRep entry rep.heap.ds ss (by omega) upper high
  have fullPrefix := put_char_procedure_prefix echoPrefix layout frame echoRep.heap.ds high
  have echoScan := get_token_echo_symbol_scan scanRep entry rep.heap.ds ss (by omega) upper (by omega)
  have fullScan := put_char_procedure_symbol_scan echoScan layout frame echoRep.heap.ds
    (by rw [echoRegs.1,decrement]; omega)
  have run : BiosExecution (firmwareCount+9) st (putCharReturn (iretData exited)) world after [.teletype request] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bios_execution_append echo.2.1 proc.2.1
  have oldAx : (putCharReturn (iretData exited)).regs .ax=st.regs .dx :=
    post.accumulator.trans (echoRegs.2.2.1 .dx (by decide) (by decide))
  have oldCharacter : readByteReg (putCharReturn (iretData exited)) .al=readByteReg st .dl := by
    change BitVec.ofNat 8 (((putCharReturn (iretData exited)).regs .ax).toNat/1)=_
    rw [oldAx]
    rfl
  have newCharacter : readByteReg (putCharReturn (iretData exited)) .dl=readByteReg st .al := by
    change BitVec.ofNat 8 (((putCharReturn (iretData exited)).regs .dx).toNat/1)=_
    rw [post.lookahead]
    exact (readByteReg_write_paired (getTokenEchoCall st) .ah _).trans echoAl
  have stack : (putCharReturn (iretData exited)).regs .sp=st.regs .sp := by
    rw [post.stack,echoRegs.1]
    apply BitVec.eq_of_toNat_eq
    have bounded := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub]
    omega
  have callerWords : ∀ offset : Word, (st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (putCharReturn (iretData exited)) .ss offset=loadWord st .ss offset := by
    intro offset above bound
    have procWord := put_char_procedure_caller_word layout frame
      (offset := offset) (by rw [echoRegs.1,decrement]; omega) bound
    exact procWord.trans (get_token_echo_caller_word entry ss (by omega) upper above bound)
  have output : GetTokenEchoSinglePost semantic st (putCharReturn (iretData exited)) scratch token records finish :=
    ⟨post.returned.trans (get_token_echo_return_word entry),fullRep,fullPrefix,fullScan,post.code,
      (post.registers .bp (by decide) (by decide) (by decide)).trans echoRegs.2.1,stack,oldCharacter,newCharacter,
      post.segments.trans echoRegs.2.2.2.1,
      (fun reg notAx notDx notSp notBp => (post.registers reg notAx notDx notSp).trans (echoRegs.2.2.1 reg notSp notBp)),
      post.direction.trans (congrArg (fun f => f.direction) echoRegs.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) echoRegs.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) echoRegs.2.2.2.2),callerWords⟩
  exact ⟨bios_execution_steps run,run,output⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_single_execution
