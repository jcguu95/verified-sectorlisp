import SectorLisp.X86.GetObjectCallerPrelude
import SectorLisp.X86.GetTokenCallerScan

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- From ONE complete actual READ182 first-caller-return trace, extract its
first GetToken118 segment and the SAME remaining caller trace. The real
CALL/MOV initialization and key-queue induction rule out early READ return.
The token is computed from original DL/input keys; no scanner endpoint,
segmentation, token result, firmware supply or successful post is assumed.
CPU/firmware counts, worlds, guards and ordered events retain the original
execution partition. Initial BIOS preservation and memory resources remain
explicit. List-versus-atom continuation is decided after this segment. -/
theorem get_object_caller_scan_segment {semantic : AssemblyLisp.EvalState}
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
    ∃ (scanCount remaining : Nat) (stopped : State) (next : BiosWorld)
      (scanEvents tailEvents : List BiosEvent) (result : TokenScanResult),
      count=scanCount+remaining ∧ events=scanEvents++tailEvents ∧ stopped.ip=118 ∧
      BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
      BiosExecutionPrefix (internCallerBoundary before) scanCount before stopped world next scanEvents ∧
      BiosExecutionUntil (internCallerBoundary before) remaining stopped out next after tailEvents ∧
      scanToken (readByteReg before .dl) [] world.keys=some result := by
  have endpoint : getObjectScanOrCaller before out := Or.inr (bios_until_stopped run)
  obtain ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,cost,eventOrder,markerRun,guarded,last⟩ :=
    bios_until_first_cut run endpoint
  obtain ⟨loopCount,entryCost,entryPrefix,loopRun,ready,loopStack,loopActive⟩ :=
    get_object_caller_loop_entry rep scan code entry room forward cs es ss lower upper fields tableSeparate zero markerRun
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have entered := (get_token_enter_execution prepared.code prepared.entry world).2.2.2.1
  obtain ⟨result,observed,post,loop118,loopCallerActive⟩ :=
    get_token_caller_scan_until assumptions ready rfl entered.entry loopStack loopRun
  have pending : readByteReg (getTokenEnter (getObjectTokenCall before)) .dl=readByteReg before .dl := by
    have enteredPending : readByteReg (getTokenEnter (getObjectTokenCall before)) .dl=
        readByteReg (getObjectTokenCall before) .dl := by
      simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
      rw [entered.registers .dx (by decide)]
    exact enteredPending.trans prepared.pending
  have originalObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [←pending]
    exact observed
  have first118 : BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents :=
    bios_until_retarget markerRun (fun state hit => Or.inl hit) post.entry
  exact ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,result,cost,eventOrder,post.entry,first118,
    guarded,last,originalObserved⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_scan_segment
