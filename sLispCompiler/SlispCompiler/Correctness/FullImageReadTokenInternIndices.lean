import SlispCompiler.Correctness.FullImageExecutionPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
/- The actual Intern interface uses CX as the scratch base and DI as its end.
The source cache is used only in the resource view; AX has no pointer premise.
Aided by Muse Spark and Codex. -/
theorem fullImage_read_token_intern_indices
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : SectorLisp.X86.State} {cache : SectorLisp.X86.Word} {limit reserve : Nat}
    {token : List SectorLisp.X86.Byte}
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg st .bp cache) limit reserve)
    (destination : st.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+BitVec.ofNat 16 token.length) :
    st.regs .cx=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      st.regs .di-st.regs .cx+1=BitVec.ofNat 16 (token.length+1) := by
  have frontier := pre.representation.runtime.evaluation.heap.frontier
  change st.regs .cx=SectorLisp.X86.encodeCell semantic.eval.data.next at frontier
  refine ⟨frontier,?_⟩
  rw [destination,frontier]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
    show (1 : SectorLisp.X86.Word).toNat=1 from by decide]
  omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read_token_intern_indices
