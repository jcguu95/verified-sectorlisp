import SectorLisp.X86.GetTokenDecision
import SectorLisp.X86.AssemblyFrame
import SectorLisp.X86.GetTokenPrefix
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The complete2/4/6 decision reads bytes and changes status flags only;
heap/atomic child bounds and the actual BP cache are transported intact. -/
theorem get_token_decision_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : TokenDecisionPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(congrFun post.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun post.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

/-- Continuing or terminating leaves the actual accumulated prefix unchanged.
The NUL byte still requires the later real store at118. -/
theorem get_token_decision_prefix {before out : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep before scratch token) (post : TokenDecisionPost before out) : TokenPrefixRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  simpa only [post.memory,post.segments] using rep.bytes i inside

/-- The real ordered table, terminal empty byte and first-match ordering
survive the complete decision with no extra stack-separation assumptions. -/
theorem get_token_decision_symbol_scan {before out : State} {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep before 0 records finish) (post : TokenDecisionPost before out) : SymbolScanRep out 0 records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro symbol name member
    have old := rep.names symbol name member
    refine ⟨symbolName_frame old.1 ?_,old.2⟩
    intro i inside
    rw [post.memory,post.segments]
  · simpa only [post.memory,post.segments] using rep.terminal

theorem get_token_decision_stack_word {before out : State} (post : TokenDecisionPost before out) (offset : Word) :
    loadWord out .ss offset=loadWord before .ss offset := by
  unfold loadWord
  rw [post.memory,post.segments]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_decision_eval_memory
#print axioms SectorLisp.X86.get_token_decision_prefix
#print axioms SectorLisp.X86.get_token_decision_symbol_scan
#print axioms SectorLisp.X86.get_token_decision_stack_word
