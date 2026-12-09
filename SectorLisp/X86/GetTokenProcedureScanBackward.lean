import SectorLisp.X86.GetTokenEnterUntil
import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenScanBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Actual initial86→first118 execution computes a finite semantic token.
The real MOV derives an empty scratch prefix from CX; loop resources are
proved from the input heap/RAM bounds. No supplied loop-entry invariant,
selected token, successful scanner or output frame is a premise. -/
theorem get_token_procedure_scan_backward {semantic : AssemblyLisp.EvalState} {before stopped : State}
    {world after : BiosWorld} {finish count : Nat} {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events) :
    ∃ result, scanToken (readByteReg before .dl) [] world.keys=some result ∧
      GetTokenScanPost semantic before stopped after (32768+4*semantic.data.next) records finish result := by
  obtain ⟨remaining,countEqual,tail,enteredCode,pre⟩ := get_token_until_enter code entry (bios_until_stopped run) run
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  obtain ⟨result,observed,post⟩ := get_token_scan_backward assumptions ready rfl pre.entry tail
  have pending : readByteReg (getTokenEnter before) .dl=readByteReg before .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [pre.registers .dx (by decide)]
  have beforeObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [← pending]
    exact observed
  have enteredStack : (getTokenEnter before).regs .sp=before.regs .sp := pre.registers .sp (by decide)
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord stopped .ss offset=loadWord before .ss offset := by
    intro offset above bound
    have enteredAbove : ((getTokenEnter before).regs .sp).toNat≤offset.toNat := by rw [enteredStack]; exact above
    have oldWord : loadWord (getTokenEnter before) .ss offset=loadWord before .ss offset := by
      simp only [loadWord,pre.memory,pre.segments]
    exact (post.caller offset enteredAbove bound).trans oldWord
  have fullPost : GetTokenScanPost semantic before stopped after (32768+4*semantic.data.next) records finish result :=
    ⟨post.entry,post.ready,post.pending,post.cache,post.remaining,
      post.stack.trans enteredStack,post.segments.trans pre.segments,
      post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
      post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
      post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),caller,
      (fun reg notAx notDx notSp notBp notSi notDi =>
        (post.registers reg notAx notDx notSp notBp notSi notDi).trans (pre.registers reg notDi))⟩
  exact ⟨result,beforeObserved,fullPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_scan_backward
