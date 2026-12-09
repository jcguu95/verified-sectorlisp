import SectorLisp.X86.GetTokenIteration
import SectorLisp.X86.TokenScanBounds

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Resources for a finite repeat scan. The allowance counts keys still
available; capacity reserves their worst-case appended bytes and the final
NUL. This is a RAM/resource invariant, not an assumed interpreter run. Entry
88 is supplied separately, so a stopping iteration can retain this invariant
at118 for the actual terminator and RET. -/
structure TokenLoopReady (semantic : AssemblyLisp.EvalState) (st : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish allowance : Nat) : Prop where
  representation : EvalMemoryRep semantic st
  «prefix» : TokenPrefixRep st scratch token
  symbols : SymbolScanRep st 0 records finish
  code : RuntimeCodeLoaded st
  scratchHigh : 32768≤scratch
  destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length)
  capacity : scratch+token.length+allowance+1<65536
  heapSeparate : 32768+4*semantic.data.next≤(st.regs .di).toNat
  forward : st.flags.direction=false
  cs : st.segments .cs=0x7c0
  es : st.segments .es=0x7c0
  ss : st.segments .ss=0x7c0
  lower : 520≤(st.regs .sp).toNat
  upper : (st.regs .sp).toNat+1<32768
  atomicSeparate : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8
  tableSeparate : finish<(st.regs .sp).toNat-8

/-- The finite input budget already supplies the single-iteration room
condition required by the real STOSB prefix. -/
theorem token_loop_ready_room {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic st scratch token records finish allowance) : scratch+token.length+1<65536 := by
  have bounded := ready.capacity
  omega

/-- An actual iteration consumes one key, appends at most one byte and
retains the complete next-iteration resource invariant. Cache changes do not
change heap capacity or atomic fields; physical SP, code and symbol-table
separation are derived from the actual frame. No fresh resource assumptions
are requested at the recursive call. -/
theorem get_token_iteration_ready {semantic : AssemblyLisp.EvalState} {before out : State}
    {key : BiosKey} {world after : BiosWorld} {scratch finish remaining : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish (remaining+1))
    (post : GetTokenIterationPost semantic before out key world after scratch token records finish) :
    TokenLoopReady (keyboardEchoState semantic key) out scratch (appendTokenByte (readByteReg before .dl) token) records finish remaining := by
  have appended := append_token_byte_length (readByteReg before .dl) token
  have capacity : scratch+(appendTokenByte (readByteReg before .dl) token).length+remaining+1<65536 := by
    have old := ready.capacity
    omega
  have beforeBound : scratch+token.length<65536 := by
    have old := ready.capacity
    omega
  have beforePoint : (before.regs .di).toNat=scratch+token.length := by
    rw [ready.destination]
    simp only [BitVec.toNat_ofNat]
    omega
  have afterPoint : (out.regs .di).toNat=scratch+(appendTokenByte (readByteReg before .dl) token).length := by
    rw [post.destination]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨post.representation,post.prefix,post.symbols,post.code,ready.scratchHigh,post.destination,capacity,?_,
    post.direction.trans ready.forward,(congrFun post.segments .cs).trans ready.cs,
    (congrFun post.segments .es).trans ready.es,(congrFun post.segments .ss).trans ready.ss,?_,?_,?_,?_⟩
  · change 32768+4*semantic.data.next≤(out.regs .di).toNat
    rw [afterPoint]
    have old := ready.heapSeparate
    rw [beforePoint] at old
    omega
  · rw [post.stack]
    exact ready.lower
  · rw [post.stack]
    exact ready.upper
  · intro symbol car cdr defined
    change semantic.atomicFields symbol=some (car,cdr) at defined
    rw [post.stack]
    exact ready.atomicSeparate symbol car cdr defined
  · rw [post.stack]
    exact ready.tableSeparate

end SectorLisp.X86

#print axioms SectorLisp.X86.token_loop_ready_room
#print axioms SectorLisp.X86.get_token_iteration_ready
