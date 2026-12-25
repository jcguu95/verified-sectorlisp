import SlispCompiler.Correctness.FullImageAssocFoundLoopEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

/-- The real DS:DI word at the hit boundary is the source Assoc value, with
its pointer bound derived from represented binding children. This is a RAM
fact at the constructed endpoint,not an assumed successful future MOV. -/
theorem fullImage_assoc_found_value_word {semantic : AssemblyConcrete.RuntimeEvalState} {st : State}
    {binding key result : Ptr} (rep : EvalMemoryRep semantic.eval st)
    (found : Lisp.fetch semantic.eval.data.heap binding=some (key,result))
    (word : st.regs .di=encodePtr binding+2) :
    loadWord st .ds (st.regs .di)=encodePtr result ∧ PtrInHeap semantic.eval.data.next result := by
  cases binding with
  | atom symbol => cases found
  | cell address =>
    have fields := rep.heap.encoded address key result found
    have bounds := rep.heap.children address key result found
    exact ⟨by rw [word];exact fields.2,bounds.2⟩

end SlispCompiler.Correctness
