import SectorLisp.X86.GetTokenNonspaceDispatch
import SectorLisp.X86.GetTokenStoreTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem token_nonspace_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

/-- Complete actual nonspace86→98 seven-instruction prefix. The first four
read-only instructions select STOSB from the actual DL byte, then the real
store/exchange/XOR produces the keyboard entry. Its sole store lies at the
original heap frontier, so every allocated cell, atomic field and BP cache
is retained. All actual XOR AF choices are extracted; no key/firmware/token
output or machine IH is assumed. INT/service and finite token loop are open. -/
theorem get_token_nonspace_prefix_execution {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=86)
    (nonspace : 32<(readByteReg st .dl).toNat) (forward : st.flags.direction=false)
    (cs : st.segments .cs=0x7c0) (es : st.segments .es=0x7c0) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 7 st out ∧ BiosExecution 7 st out world world [] ∧
      RuntimeCodeLoaded out ∧ EvalMemoryRep semantic out ∧
      GetTokenStoredKeyboardPost (getTokenSkip st) out ∧ out.regs .di=st.regs .cx+1 ∧
      (∀ actual, ArchitectureCore.Steps 7 st actual → ∃ choice, actual=getTokenStoredKeyboard choice (getTokenSkip st) ∧
        BiosExecution 7 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ EvalMemoryRep semantic actual ∧
        GetTokenStoredKeyboardPost (getTokenSkip st) actual ∧ actual.regs .di=st.regs .cx+1) := by
  have dispatch := get_token_nonspace_dispatch_execution code entry nonspace world
  have frame := dispatch.2.2.2.1
  have middleRep : EvalMemoryRep semantic (getTokenSkip st) := by
    refine ⟨?_,?_,(frame.registers .bp (by decide) (by decide)).trans rep.cache⟩
    · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
        (frame.registers .cx (by decide) (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr defined
      simpa only [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr defined
    · intro symbol car cdr defined
      simpa only [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr defined
  have scratch : 32768+4*semantic.data.next ≤ ((getTokenSkip st).regs .di).toNat := by
    simpa only [frame.destination,rep.heap.frontier,encodeCell_toNat rep.heap.capacity] using
      Nat.le_refl (32768+4*semantic.data.next)
  have actualCs : (getTokenSkip st).segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have actualEs : (getTokenSkip st).segments .es=0x7c0 := (congrFun frame.segments .es).trans es
  have tail := get_token_store_tail_execution dispatch.2.2.1 frame.entry (frame.direction.trans forward)
    actualCs actualEs (by omega) false world
  have fullBios : BiosExecution 7 st (getTokenStoredKeyboard false (getTokenSkip st)) world world [] := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 tail.2.1
  have compose : ∀ out : State, GetTokenStoredKeyboardPost (getTokenSkip st) out →
      EvalMemoryRep semantic out ∧ out.regs .di=st.regs .cx+1 := by
    intro out post
    refine ⟨get_token_store_tail_eval_memory middleRep actualEs scratch post,?_⟩
    rw [post.destination,frame.destination]
  have result := compose _ tail.2.2.2.1
  refine ⟨getTokenStoredKeyboard false (getTokenSkip st),bios_execution_steps fullBios,fullBios,tail.2.2.1,
    result.1,tail.2.2.2.1,result.2,?_⟩
  intro actual observed
  obtain ⟨middle,observedDispatch,observedTail⟩ := token_nonspace_split (n := 4) (m := 3) observed
  have same := (dispatch.2.2.2.2 middle observedDispatch).1
  subst middle
  obtain ⟨choice,equal,actualBios,actualCode,actualPost⟩ := tail.2.2.2.2 actual observedTail
  have represented := compose actual actualPost
  exact ⟨choice,equal,by simpa only [List.nil_append] using bios_execution_append dispatch.2.1 actualBios,
    actualCode,represented.1,actualPost,represented.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_nonspace_prefix_execution
