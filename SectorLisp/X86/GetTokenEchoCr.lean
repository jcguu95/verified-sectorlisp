import SectorLisp.X86.GetTokenEchoFrames
import SectorLisp.X86.PutCharCr
import SectorLisp.X86.PutCharProcedureFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure GetTokenEchoCrPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  entry : out.ip=105
  representation : EvalMemoryRep (getTokenEchoState semantic before) out
  prefixRep : TokenPrefixRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  cache : out.regs .bp=before.regs .ax
  stack : out.regs .sp=before.regs .sp
  oldCharacter : readByteReg out .al=readByteReg before .dl
  newCharacter : readByteReg out .dl=BitVec.ofNat 8 10
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- Complete CR GetToken echo100→105 contains two actual firmware services
and the pinned CR/LF loop. BP retains the original keyboard AX (including CR)
while the returned DL is LF10. Old AL, stack105, heap/token/table/caller frames
are derived. Both real firmware paths, independent ABIs and AF are explicit. -/
theorem get_token_echo_cr_execution {semantic : AssemblyLisp.EvalState} {st exitedOne exitedTwo : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {imageOne imageTwo : Word} {firmwareOne firmwareTwo : Nat}
    {crRequest lfRequest : TeletypeRequest} {world middle after : BiosWorld}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (cr : readByteReg st .al=BitVec.ofNat 8 13)
    (validOne : FlagsImage (putCharRequestState (getTokenEchoCall st)).flags imageOne)
    (firmwareFirst : ArchitectureCore.Steps firmwareOne
      (interruptData (putCharRequestState (getTokenEchoCall st)) (BitVec.ofNat 8 16) 2 imageOne) exitedOne)
    (returnedOne : ArchitectureCore.decode (fetch exitedOne)=some (.iret,1))
    (serviceOne : BiosService (interruptData (putCharRequestState (getTokenEchoCall st)) (BitVec.ofNat 8 16) 2 imageOne)
      exitedOne world middle (.teletype crRequest))
    (abiOne : PutCharFirmwareFrame (putCharRequestState (getTokenEchoCall st)) exitedOne imageOne)
    (auxiliary : Bool)
    (validTwo : FlagsImage (putCharRequestState (putCharLfStart auxiliary exitedOne)).flags imageTwo)
    (firmwareSecond : ArchitectureCore.Steps firmwareTwo
      (interruptData (putCharRequestState (putCharLfStart auxiliary exitedOne)) (BitVec.ofNat 8 16) 2 imageTwo) exitedTwo)
    (returnedTwo : ArchitectureCore.decode (fetch exitedTwo)=some (.iret,1))
    (serviceTwo : BiosService (interruptData (putCharRequestState (putCharLfStart auxiliary exitedOne)) (BitVec.ofNat 8 16) 2 imageTwo)
      exitedTwo middle after (.teletype lfRequest))
    (abiTwo : PutCharFirmwareFrame (putCharRequestState (putCharLfStart auxiliary exitedOne)) exitedTwo imageTwo) :
    ArchitectureCore.Steps (firmwareOne+firmwareTwo+15) st (putCharReturn (iretData exitedTwo)) ∧
      BiosExecution (firmwareOne+firmwareTwo+15) st (putCharReturn (iretData exitedTwo)) world after
        [.teletype crRequest,.teletype lfRequest] ∧
      GetTokenEchoCrPost semantic st (putCharReturn (iretData exitedTwo)) scratch token records finish := by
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
  have echoCr : readByteReg (getTokenEchoCall st) .al=BitVec.ofNat 8 13 := echoAl.trans cr
  have echoCs := (congrFun echoRegs.2.2.2.1 .cs).trans cs
  have requestLayout : InterruptLayout (putCharRequestState (getTokenEchoCall st)) :=
    ⟨layout.ss,layout.lower,layout.upper⟩
  have proc := put_char_cr_execution echo.2.2.2.1 echo.2.2.2.2.1 echoCs requestLayout echoCr
    validOne firmwareFirst returnedOne serviceOne abiOne auxiliary validTwo firmwareSecond returnedTwo serviceTwo abiTwo
  have crPrefix := put_char_cr_prefix_execution echo.2.2.2.1 echo.2.2.2.2.1 echoCs requestLayout echoCr
    validOne firmwareFirst returnedOne serviceOne abiOne auxiliary
  have post := proc.2.2
  have frame : PutCharProcedureFrame (getTokenEchoCall st) (putCharReturn (iretData exitedTwo)) :=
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
  have run : BiosExecution (firmwareOne+firmwareTwo+15) st (putCharReturn (iretData exitedTwo)) world after [.teletype crRequest,.teletype lfRequest] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bios_execution_append echo.2.1 proc.2.1
  have oldAx : (putCharReturn (iretData exitedTwo)).regs .ax=st.regs .dx :=
    post.accumulator.trans (echoRegs.2.2.1 .dx (by decide) (by decide))
  have oldCharacter : readByteReg (putCharReturn (iretData exitedTwo)) .al=readByteReg st .dl := by
    change BitVec.ofNat 8 (((putCharReturn (iretData exitedTwo)).regs .ax).toNat/1)=_
    rw [oldAx]
    rfl
  have newCharacter : readByteReg (putCharReturn (iretData exitedTwo)) .dl=BitVec.ofNat 8 10 := by
    change BitVec.ofNat 8 (((putCharReturn (iretData exitedTwo)).regs .dx).toNat/1)=_
    rw [post.lookahead]
    exact (readByteReg_write_paired (putCharLfStart auxiliary exitedOne) .ah _).trans crPrefix.2.2.character
  have stack : (putCharReturn (iretData exitedTwo)).regs .sp=st.regs .sp := by
    rw [post.stack,echoRegs.1]
    apply BitVec.eq_of_toNat_eq
    have bounded := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub]
    omega
  have callerWords : ∀ offset : Word, (st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (putCharReturn (iretData exitedTwo)) .ss offset=loadWord st .ss offset := by
    intro offset above bound
    have procWord := put_char_procedure_caller_word layout frame
      (offset := offset) (by rw [echoRegs.1,decrement]; omega) bound
    exact procWord.trans (get_token_echo_caller_word entry ss (by omega) upper above bound)
  have output : GetTokenEchoCrPost semantic st (putCharReturn (iretData exitedTwo)) scratch token records finish :=
    ⟨post.returned.trans (get_token_echo_return_word entry),fullRep,fullPrefix,fullScan,post.code,
      (post.registers .bp (by decide) (by decide) (by decide)).trans echoRegs.2.1,stack,oldCharacter,newCharacter,
      post.segments.trans echoRegs.2.2.2.1,
      (fun reg notAx notDx notSp notBp => (post.registers reg notAx notDx notSp).trans (echoRegs.2.2.1 reg notSp notBp)),
      post.direction.trans (congrArg (fun f => f.direction) echoRegs.2.2.2.2),
      post.interrupt.trans (congrArg (fun f => f.interrupt) echoRegs.2.2.2.2),
      post.trap.trans (congrArg (fun f => f.trap) echoRegs.2.2.2.2),callerWords⟩
  exact ⟨bios_execution_steps run,run,output⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_cr_execution
