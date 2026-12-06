import SectorLisp.X86.GetTokenScanForward
import SectorLisp.X86.GetTokenTerminateSymbols

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The caller-visible token after the real NUL store/XCHG/RET. AX is the
actual last saved character word, not an invented first-token byte. -/
structure GetTokenScanReturnPost (semantic : AssemblyLisp.EvalState) (before stopped out : State)
    (after : BiosWorld) (scratch : Nat) (records : List (Nat × List Byte)) (finish : Nat)
    (result : TokenScanResult) : Prop where
  representation : EvalMemoryRep (keyboardEchoState semantic result.cache) out
  tokenRep : ScratchTokenRep out scratch result.token
  symbols : SymbolScanRep out 0 records finish
  code : RuntimeCodeLoaded out
  character : out.regs .ax=stopped.regs .si
  cache : out.regs .bp=result.cache.word
  pending : readByteReg out .dl=result.pending
  remaining : after.keys=result.remaining
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  destination : out.regs .di=BitVec.ofNat 16 (scratch+result.token.length)
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → reg ≠ .bp → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg

/-- The actual118→caller suffix closes the represented token and returns
through the original caller word. The scan post supplies complete derived
resources; BH0 is the true byte written by the terminator. Its propagation
from the original scan entry requires the separate BX-preservation frame. -/
theorem get_token_scan_finish_execution {semantic : AssemblyLisp.EvalState} {before stopped : State}
    {after : BiosWorld} {scratch finish : Nat} {records : List (Nat × List Byte)} {result : TokenScanResult}
    (scan : GetTokenScanPost semantic before stopped after scratch records finish result)
    (zero : readByteReg stopped .bh=0) :
    ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      BiosExecution 3 stopped (getTokenReturn stopped) after after [] ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after scratch records finish result := by
  have ready := scan.ready
  have returned := get_token_return_execution ready.representation ready.prefix ready.destination zero ready.code scan.entry
    ready.cs ready.ss ready.heapSeparate ready.upper after
  have post := returned.2.2.1
  have symbols := get_token_return_symbol_scan ready.symbols ready.representation.heap.ds (by have high := ready.heapSeparate; omega)
  have beforeBound : (before.regs .sp).toNat+1<32768 := by
    have bounded := ready.upper
    rw [scan.stack] at bounded
    exact bounded
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getTokenReturn stopped) .ss offset=loadWord before .ss offset := by
    intro offset above bound
    exact (post.callerWords offset bound).trans (scan.caller offset above bound)
  have callerReturn : (getTokenReturn stopped).ip=loadWord before .ss (before.regs .sp) := by
    rw [post.returned,scan.stack]
    exact scan.caller (before.regs .sp) (Nat.le_refl _) beforeBound
  have pending : readByteReg (getTokenReturn stopped) .dl=result.pending := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_false]
    rw [post.registers .dx (by decide) (by decide) (by decide)]
    exact scan.pending
  have fullPost : GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after scratch records finish result :=
    ⟨post.representation,post.tokenRep,symbols,post.code,post.character,
      (post.registers .bp (by decide) (by decide) (by decide)).trans scan.cache,pending,scan.remaining,callerReturn,
      by rw [post.stack,scan.stack],post.destination.trans ready.destination,post.segments.trans scan.segments,
      (congrArg (fun flags => flags.direction) post.flags).trans scan.direction,
      (congrArg (fun flags => flags.interrupt) post.flags).trans scan.interrupt,
      (congrArg (fun flags => flags.trap) post.flags).trans scan.trap,caller,by
        intro reg notAx notDx notSp notBp notSi notDi
        exact (post.registers reg notAx notSi notSp).trans (scan.registers reg notAx notDx notSp notBp notSi notDi)⟩
  exact ⟨returned.1,returned.2.1,fullPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_scan_finish_execution
