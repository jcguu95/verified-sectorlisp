import SectorLisp.X86.GetObjectCallerScan
import SectorLisp.X86.GetTokenCallerReturn
import SectorLisp.X86.GetObjectTokenBackward
import SectorLisp.X86.GetTokenProcedureScanBackward

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- ONE complete actual READ182 first-caller-return trace determines its
GetToken result, returned character and real185 continuation. The actual
first118 prefix and all three return instructions are derived from that
same execution. No operational segmentation, observed return suffix,
selected token, finite BIOS supply or successful machine post is a premise.
The remaining caller trace keeps the original worlds and ordered events.
This stops before CMP/JE and covers both atom and list continuations. -/
theorem get_object_caller_token_return {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ (scanCount remaining : Nat) (stopped returned : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+3+remaining ∧ events=scanEvents++tailEvents ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      ArchitectureCore.Steps 3 stopped returned ∧
      BiosExecutionPrefix (internCallerBoundary before) (scanCount+3) before returned world next scanEvents ∧
      BiosExecutionUntil (internCallerBoundary before) remaining returned out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped returned next
        (32768+4*semantic.data.next) records finish result ∧
      returned.ip=185 ∧ returned.regs .sp=before.regs .sp ∧
      (readByteReg returned .al=40 ↔ result.token=[40]) ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  obtain ⟨scanCount,suffixCount,stopped,next,scanEvents,tailEvents,firstResult,
      cost,eventOrder,stoppedEntry,scanRun,scanPrefix,callerTail,firstObserved⟩ :=
    get_object_caller_scan_segment assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  obtain ⟨calledCount,callCost,calledTail⟩ := get_object_token_until_call code entry stoppedEntry scanRun
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  obtain ⟨scanResult,calledObserved,scanPost⟩ := get_token_procedure_scan_backward assumptions
    prepared.representation prepared.symbols prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss
    prepared.lower prepared.upper prepared.fields prepared.tableSeparate calledTail
  have ready := scanPost.ready
  have stoppedStack : stopped.regs .sp=before.regs .sp-2 :=
    scanPost.stack.trans (get_object_token_call_registers before).1
  have stoppedZero : readByteReg stopped .bh=0 := by
    have bx := scanPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [bx]
    exact prepared.zero
  obtain ⟨remaining,returnCost,returnPrefix,tail,suffixSteps,returnPost,returnStack,returnActive⟩ :=
    get_token_caller_until_return ready.representation ready.«prefix» ready.destination stoppedZero ready.code scanPost.entry
      ready.cs ready.ss ready.heapSeparate ready.upper stoppedStack callerTail
  obtain ⟨result,fullSteps,fullBios,observed,post,returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_object_token_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero
      scanRun suffixSteps
  have fullPrefix : BiosExecutionPrefix (internCallerBoundary before) (scanCount+3) before
      (getTokenReturn stopped) world next scanEvents := by
    simpa only [List.append_nil] using bios_prefix_append scanPrefix returnPrefix
  exact ⟨scanCount,remaining,stopped,getTokenReturn stopped,next,scanEvents,tailEvents,result,
    by omega,eventOrder,scanRun,suffixSteps,fullPrefix,tail,observed,post,
    returnedEntry,returnedStack,classification,nonempty,lastKey⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_token_return
