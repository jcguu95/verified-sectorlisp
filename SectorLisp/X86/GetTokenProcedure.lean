import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenScanProcedure

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Full forward execution from the actual GetToken entry86, using real
CX as scratch frontier. The finite scanner starts with an empty prefix and
the actual pending DL. Interpreter instructions, firmware paths, NUL store,
RET, caller word and complete memory representation are all retained.
The BIOS supply is an explicit finite-termination/ABI condition. General
reader reachability and arbitrary admitted-run inversion remain separate. -/
theorem get_token_procedure_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {finish : Nat} {records : List (Nat × List Byte)} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result) :
    ∃ count stopped after events, ArchitectureCore.Steps count before (getTokenReturn stopped) ∧
      BiosExecution count before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after (32768+4*semantic.data.next) records finish result ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  have entered := get_token_enter_execution code entry world
  have pre := entered.2.2.2.1
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [pre.registers .dx (by decide)]
  have zeroEntered : readByteReg (getTokenEnter before) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false,ite_true]
    rw [pre.registers .bx (by decide)]
    exact zero
  have scanObserved : scanToken (readByteReg (getTokenEnter before) .dl) [] world.keys=some result := by
    rw [pending]
    exact observed
  obtain ⟨count,stopped,after,events,steps,bios,post,nonempty,lastKey⟩ :=
    get_token_scan_return_forward supply ready rfl pre.entry zeroEntered scanObserved
  have run : BiosExecution (1+count) before (getTokenReturn stopped) world after events := by
    simpa only [List.nil_append] using bios_execution_append entered.2.1 bios
  have enteredStack : (getTokenEnter before).regs .sp=before.regs .sp := pre.registers .sp (by decide)
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter before).regs .sp).toNat≤offset.toNat := by rw [enteredStack]; exact above
    have earlier : loadWord (getTokenEnter before) .ss offset=loadWord before .ss offset := by
      simp only [loadWord,pre.memory,pre.segments]
    exact (post.caller offset enteredAbove bound).trans earlier
  have returned : (getTokenReturn stopped).ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned,enteredStack]
    simp only [loadWord,pre.memory,pre.segments]
  have fullPost : GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after
      (32768+4*semantic.data.next) records finish result :=
    ⟨post.representation,post.tokenRep,post.symbols,post.code,post.character,post.cache,post.pending,post.remaining,returned,
      by rw [post.stack,enteredStack],post.destination,post.segments.trans pre.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),caller,
      (fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (pre.registers reg notDi))⟩
  exact ⟨1+count,stopped,after,events,bios_execution_steps run,run,fullPost,nonempty,lastKey⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_forward
