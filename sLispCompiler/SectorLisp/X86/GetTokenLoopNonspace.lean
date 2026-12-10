import SectorLisp.X86.GetTokenLoopDispatch
import SectorLisp.X86.GetTokenStoreTail
import SectorLisp.X86.GetTokenPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem token_loop_nonspace_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,front,back⟩ := ih tail
      exact ⟨middle,.succ first front,back⟩

/-- Actual repeat88→98 nonspace path appends the real current DL at DI,
retains every earlier token byte and saves the just-appended word in SI.
Six instructions include the true STOSB/XCHG/XOR; the initial MOV DI,CX is
not repeated. Every AF choice preserves heap/atomic/cache and prefix. -/
theorem get_token_loop_nonspace_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch : Nat} {token : List Byte}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536) (high : 32768+4*semantic.data.next≤(st.regs .di).toNat)
    (code : RuntimeCodeLoaded st) (entry : st.ip=88) (nonspace : 32<(readByteReg st .dl).toNat)
    (forward : st.flags.direction=false) (cs : st.segments .cs=0x7c0) (es : st.segments .es=0x7c0)
    (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 6 st out ∧ BiosExecution 6 st out world world [] ∧
      RuntimeCodeLoaded out ∧ EvalMemoryRep semantic out ∧ TokenPrefixRep out scratch (token++[readByteReg st .dl]) ∧
      GetTokenStoredKeyboardPost (getTokenLoopSkip st) out ∧ out.regs .di=st.regs .di+1 ∧
      (∀ actual, ArchitectureCore.Steps 6 st actual → ∃ choice, actual=getTokenStoredKeyboard choice (getTokenLoopSkip st) ∧
        BiosExecution 6 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ EvalMemoryRep semantic actual ∧
        TokenPrefixRep actual scratch (token++[readByteReg st .dl]) ∧
        GetTokenStoredKeyboardPost (getTokenLoopSkip st) actual ∧ actual.regs .di=st.regs .di+1) := by
  have dispatch := get_token_loop_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have notSpace : ¬(readByteReg st .dl).toNat≤32 := by omega
  have middleIp : (getTokenLoopSkip st).ip=94 := by simpa only [if_neg notSpace] using frame.entry
  have middleRep := get_token_loop_dispatch_eval_memory rep frame
  have middleEs : (getTokenLoopSkip st).segments .es=0x7c0 := (congrFun frame.segments .es).trans es
  have middleCs : (getTokenLoopSkip st).segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip st).regs .di).toNat := by rw [frame.registers .di (by decide)]; exact high
  have middleDestination : (getTokenLoopSkip st).regs .di=BitVec.ofNat 16 (scratch+token.length) :=
    (frame.registers .di (by decide)).trans destination
  have middlePrefix : TokenPrefixRep (getTokenLoopSkip st) scratch token := by
    refine ⟨prefixRep.bound,prefixRep.nonzero,?_⟩
    intro i inside
    simpa only [frame.memory,frame.segments] using prefixRep.bytes i inside
  have nonzero : readByteReg (getTokenLoopSkip st) .al ≠ 0 := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    change (readByteReg (getTokenLoopSkip st) .al).toNat=0 at numeric
    rw [frame.character] at numeric
    omega
  have storedPrefix := get_token_store_prefix middlePrefix middleDestination middleRep.heap.ds middleEs room nonzero
  have storedPrefixDl : TokenPrefixRep (getTokenStore (getTokenLoopSkip st)) scratch (token++[readByteReg st .dl]) := by
    simpa only [frame.character] using storedPrefix
  have tail := get_token_store_tail_execution dispatch.2.2.1 middleIp (frame.direction.trans forward)
    middleCs middleEs (by omega) false world
  have storeSegments : (getTokenStore (getTokenLoopSkip st)).segments=(getTokenLoopSkip st).segments := rfl
  have compose : ∀ out : State, GetTokenStoredKeyboardPost (getTokenLoopSkip st) out →
      EvalMemoryRep semantic out ∧ TokenPrefixRep out scratch (token++[readByteReg st .dl]) ∧ out.regs .di=st.regs .di+1 := by
    intro out post
    refine ⟨get_token_store_tail_eval_memory middleRep middleEs middleHigh post,?_,?_⟩
    · refine ⟨storedPrefixDl.bound,storedPrefixDl.nonzero,?_⟩
      intro i inside
      simpa only [post.memory,post.segments,storeSegments] using storedPrefixDl.bytes i inside
    · rw [post.destination,frame.registers .di (by decide)]
  have represented := compose _ tail.2.2.2.1
  have run : BiosExecution 6 st (getTokenStoredKeyboard false (getTokenLoopSkip st)) world world [] := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 tail.2.1
  refine ⟨getTokenStoredKeyboard false (getTokenLoopSkip st),bios_execution_steps run,run,tail.2.2.1,
    represented.1,represented.2.1,tail.2.2.2.1,represented.2.2,?_⟩
  intro actual observed
  obtain ⟨middle,front,back⟩ := token_loop_nonspace_split (n := 3) (m := 3) observed
  have same := (dispatch.2.2.2.2 middle front).1
  cases same
  obtain ⟨choice,equal,actualBios,actualCode,actualPost⟩ := tail.2.2.2.2 actual back
  have actualRep := compose actual actualPost
  exact ⟨choice,equal,by simpa only [List.nil_append] using bios_execution_append dispatch.2.1 actualBios,
    actualCode,actualRep.1,actualRep.2.1,actualPost,actualRep.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_nonspace_execution
