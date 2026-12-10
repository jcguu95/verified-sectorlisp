import SectorLisp.X86.GetTokenEntryPrelude
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The real CX heap frontier supplies scratch location and high separation.
The empty token invariant follows from unchanged RAM; it is not a caller
hypothesis about an already executing loop. The input allowance reserves
worst-case token bytes and the final terminator below the16-bit limit. -/
theorem get_token_enter_ready {semantic : AssemblyLisp.EvalState} {before out : State}
    {finish allowance : Nat} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (post : GetTokenEnterPost before out)
    (room : 32768+4*semantic.data.next+allowance+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8) :
    TokenLoopReady semantic out (32768+4*semantic.data.next) [] records finish allowance := by
  have represented := get_token_enter_eval_memory rep post
  have symbols : SymbolScanRep out 0 records finish := by
    apply symbol_scan_frame scan
    intro offset inside
    rw [post.memory,post.segments]
  have loaded : RuntimeCodeLoaded out := by
    intro i inside
    rw [post.memory,post.segments]
    exact code i inside
  have prefixRep : TokenPrefixRep out (32768+4*semantic.data.next) [] := by
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_nil]
      omega
    · intro byte member
      simp at member
    · intro i inside
      simp at inside
  have destination : out.regs .di=BitVec.ofNat 16 (32768+4*semantic.data.next) := post.destination.trans rep.heap.frontier
  have address : (out.regs .di).toNat=32768+4*semantic.data.next := by
    rw [post.destination,rep.heap.frontier,encodeCell_toNat rep.heap.capacity]
  refine ⟨represented,prefixRep,symbols,loaded,by omega,?_,?_,?_,?_,
    (congrFun post.segments .cs).trans cs,(congrFun post.segments .es).trans es,
    (congrFun post.segments .ss).trans ss,?_,?_,?_,?_⟩
  · simpa only [List.length_nil,Nat.add_zero] using destination
  · simpa only [List.length_nil,Nat.add_zero] using room
  · omega
  · exact (congrArg (fun flags => flags.direction) post.flags).trans forward
  · rw [post.registers .sp (by decide)]
    exact lower
  · rw [post.registers .sp (by decide)]
    exact upper
  · intro symbol car cdr defined
    rw [post.registers .sp (by decide)]
    exact fields symbol car cdr defined
  · rw [post.registers .sp (by decide)]
    exact tableSeparate

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_enter_ready
