import SectorLisp.X86.InternPreparation
import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- BP becomes the actual comparison count. The semantic cache update comes
from the original DI/CX words, independently of any proposed output state. -/
def internPreparedState (semantic : AssemblyLisp.EvalState) (before : State) : AssemblyLisp.EvalState :=
  {semantic with cache := before.regs .di-before.regs .cx+1}

theorem intern_preparation_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : InternPreparationPost before out) :
    EvalMemoryRep (internPreparedState semantic before) out := by
  refine ⟨?_,?_,post.countWord⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide) (by decide)).trans rep.heap.frontier,
      rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr found
  · intro symbol car cdr found
    simpa [internPreparedState,MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr found

/-- Preparation changes neither DS token bytes nor their terminating NUL. -/
theorem intern_preparation_token {before out : State} {scratch : Nat} {token : List Byte}
    (rep : ScratchTokenRep before scratch token) (post : InternPreparationPost before out) :
    ScratchTokenRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_,?_⟩
  · intro i inside
    simpa [post.memory,post.segments] using rep.bytes i inside
  · simpa [post.memory,post.segments] using rep.terminator

/-- The actual entire ordered, NUL-delimited symbol table survives preparation,
including its empty frontier record; a weaker unordered names view is not used. -/
theorem intern_preparation_symbol_scan {before out : State} {start finish : Nat}
    {records : List (Nat × List Byte)} (rep : SymbolScanRep before start records finish)
    (post : InternPreparationPost before out) : SymbolScanRep out start records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro offset name member
    have represented := rep.names offset name member
    refine ⟨symbolName_frame represented.1 ?_,represented.2⟩
    intro i inside
    rw [post.memory,post.segments]
  · simpa [post.memory,post.segments] using rep.terminal

structure InternPreparedPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : Prop where
  raw : InternPreparationPost before out
  representation : EvalMemoryRep (internPreparedState semantic before) out
  tokenRep : ScratchTokenRep out scratch token
  scanRep : SymbolScanRep out 0 records finish
  count : (out.regs .bp).toNat = token.length+1
  savedWord : loadWord out .ss (before.regs .sp) = loadWord before .ss (before.regs .sp)

/-- Actual preparation carries all typed memory into the candidate loop while
updating the raw BP cache to its derived count. The saved stack word remains
exactly what the original machine contained. PUSH189 must establish that this
word is the token pointer; no desired saved word is assumed here. -/
theorem intern_preparation_represented_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (tokenRep : ScratchTokenRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish)
    (scratchStart : (st.regs .cx).toNat = scratch)
    (scratchFinish : (st.regs .di).toNat = scratch+token.length)
    (countBound : token.length+1 < 65536)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 190) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 4 st out ∧ BiosExecution 4 st out world world [] ∧
      RuntimeCodeLoaded out ∧ InternPreparedPost semantic st out scratch token records finish ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual → BiosExecution 4 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ InternPreparedPost semantic st actual scratch token records finish) := by
  have liftPost : ∀ out, InternPreparationPost st out → InternPreparedPost semantic st out scratch token records finish := by
    intro out post
    refine ⟨post,intern_preparation_eval_memory rep post,intern_preparation_token tokenRep post,
      intern_preparation_symbol_scan scanRep post,intern_preparation_count post scratchStart scratchFinish countBound,?_⟩
    unfold loadWord
    rw [post.memory,post.segments]
  have run := intern_preparation_execution code entry false world
  refine ⟨internPreparation4 false st,run.1,run.2.1,run.2.2.1,liftPost _ run.2.2.2.1,?_⟩
  intro actual observed
  obtain ⟨auxiliary,same,bios,actualCode,actualPost⟩ := run.2.2.2.2 actual observed
  exact ⟨bios,actualCode,liftPost actual actualPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_preparation_eval_memory
#print axioms SectorLisp.X86.intern_preparation_token
#print axioms SectorLisp.X86.intern_preparation_symbol_scan
#print axioms SectorLisp.X86.intern_preparation_represented_execution
