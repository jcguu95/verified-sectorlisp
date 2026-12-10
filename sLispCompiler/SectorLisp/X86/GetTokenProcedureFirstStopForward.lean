import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenScanFirstStopForward
import SectorLisp.X86.GetTokenScanFinish
import SectorLisp.X86.TokenScanTailSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Construct the actual initial86→first118 scan from computed semantic
success and finite BIOS supply. Real MOV derives scratch from CX and an
empty prefix; every preceding interpreter boundary is checked by prefixes. -/
theorem get_token_procedure_first_stop_scan_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {finish : Nat} {records : List (Nat × List Byte)} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result) :
    ∃ count stopped after events,
      BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events ∧
      GetTokenScanPost semantic before stopped after (32768+4*semantic.data.next) records finish result := by
  have entered := get_token_enter_execution code entry world
  have pre := entered.2.2.2.1
  have entryPrefix := get_token_cpu_prefix code .enter entry (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (getTokenEnter before) world world [] at entryPrefix
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [pre.registers .dx (by decide)]
  have enteredObserved : scanToken (readByteReg (getTokenEnter before) .dl) [] world.keys=some result := by
    rw [pending]
    exact observed
  obtain ⟨count,stopped,after,events,steps,tail,post⟩ := get_token_scan_first_stop_forward supply ready rfl pre.entry enteredObserved
  have run : BiosExecutionUntil (fun state => state.ip=118) (1+count) before stopped world after events := by
    simpa only [List.nil_append] using bios_prefix_until_append entryPrefix tail
  have enteredStack : (getTokenEnter before).regs .sp=before.regs .sp := pre.registers .sp (by decide)
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord stopped .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter before).regs .sp).toNat≤offset.toNat := by rw [enteredStack]; exact above
    have earlier : loadWord (getTokenEnter before) .ss offset=loadWord before .ss offset := by
      simp only [loadWord,pre.memory,pre.segments]
    exact (post.caller offset enteredAbove bound).trans earlier
  have fullPost : GetTokenScanPost semantic before stopped after (32768+4*semantic.data.next) records finish result :=
    ⟨post.entry,post.ready,post.pending,post.cache,post.remaining,post.stack.trans enteredStack,
      post.segments.trans pre.segments,post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),caller,
      (fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (pre.registers reg notDi))⟩
  exact ⟨1+count,stopped,after,events,run,fullPost⟩

/-- Full initial86 construction retains its first-stop scan boundary and
actual three-instruction NUL/XCHG/RET suffix, exact full architecture/BIOS
execution and caller-visible semantic memory/cache/token contract. -/
theorem get_token_procedure_first_stop_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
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
    ∃ count stopped after events,
      BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      ArchitectureCore.Steps (count+3) before (getTokenReturn stopped) ∧
      BiosExecution (count+3) before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after (32768+4*semantic.data.next) records finish result ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨count,stopped,after,events,run,post⟩ := get_token_procedure_first_stop_scan_forward supply rep scan code entry room
    forward cs es ss lower upper fields tableSeparate observed
  have stoppedZero : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zero
  have finished := get_token_scan_finish_execution post stoppedZero
  have fullRun : BiosExecution (count+3) before (getTokenReturn stopped) world after events := by
    simpa only [List.append_nil] using bios_execution_append (bios_until_raw run) finished.2.1
  exact ⟨count,stopped,after,events,run,finished.1,bios_execution_steps fullRun,fullRun,finished.2.2,
    scan_token_nonempty observed,scan_token_last_key observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_first_stop_scan_forward
#print axioms SectorLisp.X86.get_token_procedure_first_stop_forward
