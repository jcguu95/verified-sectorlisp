import SectorLisp.X86.GetObjectTokenAtomBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The pure cache update performed by Intern after READ's token scan.
The cached key is superseded by the derived comparison count, length+1. -/
def readAtomPreparedState (semantic : AssemblyLisp.EvalState) (token : List Byte) : AssemblyLisp.EvalState :=
  {semantic with cache := BitVec.ofNat 16 (token.length+1)}

theorem get_object_token_intern_count {semantic : AssemblyLisp.EvalState}
    {returned middle : State} {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (upper : (returned.regs .sp).toNat+1<32768) :
    returned.regs .di-returned.regs .cx+1=BitVec.ofNat 16 (result.token.length+1) := by
  have indices := get_object_token_branch_indices branch upper
  have cx : (returned.regs .cx).toNat=32768+4*semantic.data.next := by
    rw [←branch.frame.registers]
    exact indices.1
  have di : (returned.regs .di).toNat=32768+4*semantic.data.next+result.token.length := by
    rw [←branch.frame.registers]
    exact indices.2.1
  have bound := branch.token.bound
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
    show (1 : Word).toNat=1 from by decide,cx,di]
  omega

theorem get_object_token_intern_state {semantic : AssemblyLisp.EvalState}
    {returned middle : State} {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (upper : (returned.regs .sp).toNat+1<32768) :
    internPreparedState (keyboardEchoState semantic result.cache) returned=
      readAtomPreparedState semantic result.token := by
  change {semantic with cache := returned.regs .di-returned.regs .cx+1}=
    {semantic with cache := BitVec.ofNat 16 (result.token.length+1)}
  rw [get_object_token_intern_count branch upper]

/-- The complete Intern post refines a pure READ-atom cache state and the
semantic ordered internName result, including the output name-table scan.
No CPU register or chosen output state appears in that semantic state. -/
theorem get_object_token_atom_semantic_result {semantic : AssemblyLisp.EvalState}
    {returned middle out : State} {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (upper : (returned.regs .sp).toNat+1<32768)
    (post : InternProcedurePost (keyboardEchoState semantic result.cache) returned out
      (32768+4*semantic.data.next) finish result.token records) :
    EvalMemoryRep (readAtomPreparedState semantic result.token) out ∧
      out.regs .ax=encodePtr (.atom (internName result.token records finish).symbol) ∧
      SymbolScanRep out 0 (internName result.token records finish).records
        (internName result.token records finish).finish := by
  have representation : EvalMemoryRep (readAtomPreparedState semantic result.token) out := by
    rw [←get_object_token_intern_state branch upper]
    exact post.representation
  exact ⟨representation,post.result,post.scanRep⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_intern_count
#print axioms SectorLisp.X86.get_object_token_intern_state
#print axioms SectorLisp.X86.get_object_token_atom_semantic_result
