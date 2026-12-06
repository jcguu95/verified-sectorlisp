import SectorLisp.X86.GetObjectTokenDispatchBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- A represented GetToken/READ branch supplies Intern's actual CX/DI
inputs. The high scratch frontier also derives the token/count bounds and
separation from the lower caller stack; these are not additional oracles. -/
theorem get_object_token_branch_indices {semantic : AssemblyLisp.EvalState}
    {returned middle : State} {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (upper : (returned.regs .sp).toNat+1<32768) :
    (middle.regs .cx).toNat=32768+4*semantic.data.next ∧
    (middle.regs .di).toNat=32768+4*semantic.data.next+result.token.length ∧
    result.token.length+1<65536 ∧ (middle.regs .sp).toNat≤32768+4*semantic.data.next := by
  have frontier : (middle.regs .cx).toNat=32768+4*semantic.data.next := by
    rw [branch.representation.heap.frontier,encodeCell_toNat branch.representation.heap.capacity]
    rfl
  have destination : (middle.regs .di).toNat=32768+4*semantic.data.next+result.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have countBound : result.token.length+1<65536 := by
    have bound := branch.token.bound
    omega
  have separate : (middle.regs .sp).toNat≤32768+4*semantic.data.next := by
    rw [branch.frame.registers]
    omega
  exact ⟨frontier,destination,countBound,separate⟩

/-- The non-parenthesis semantic branch reaches the complete actual Intern
procedure, including existing-first-match and absent-name append. Read-only
CMP/JE transports all caller resources. Append resources remain conditional
on a missing name; the final semantic pointer is internName's computed result.
This lemma begins after the proved READ branch, and retains the full Intern
return post rooted at the actual GetToken-return state. -/
theorem get_object_token_atom_execution {semantic : AssemblyLisp.EvalState}
    {returned middle : State} {pending : Byte} {keys : List BiosKey}
    {records : List (Nat × List Byte)} {finish : Nat} {result : TokenScanResult}
    (branch : GetObjectTokenBranchPost semantic returned middle
      (32768+4*semantic.data.next) records finish result)
    (observed : scanToken pending [] keys=some result) (notOpening : result.token≠[40])
    (es : returned.segments .es=0x7c0) (forward : returned.flags.direction=false)
    (zero : readByteReg returned .bh=0) (cs : returned.segments .cs=0x7c0) (ss : returned.segments .ss=0x7c0)
    (lower : 514≤(returned.regs .sp).toNat) (upper : (returned.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat-2)
    (tableSeparate : finish<(returned.regs .sp).toNat-2)
    (appendResources : firstInitialName result.token records=none →
      InternAppendResources (keyboardEchoState semantic result.cache) returned
        (32768+4*semantic.data.next) finish result.token)
    (world : BiosWorld) :
    ∃ steps out, ArchitectureCore.Steps steps middle out ∧ BiosExecution steps middle out world world [] ∧
      InternProcedurePost (keyboardEchoState semantic result.cache) returned out
        (32768+4*semantic.data.next) finish result.token records ∧
      (∀ actual, ArchitectureCore.Steps steps middle actual → BiosExecution steps middle actual world world [] ∧
        InternProcedurePost (keyboardEchoState semantic result.cache) returned actual
          (32768+4*semantic.data.next) finish result.token records) := by
  have indices := get_object_token_branch_indices branch upper
  have entry : middle.ip=189 := by
    simpa only [if_neg notOpening] using branch.entry
  have nonempty : result.token≠[] := by
    intro empty
    have length := scan_token_nonempty observed
    rw [empty] at length
    simp at length
  have actualZero : readByteReg middle .bh=0 := by
    simpa only [readByteReg,branch.frame.registers] using zero
  obtain ⟨steps,out,run,bios,post,allActual⟩ :=
    intern_procedure_execution branch.representation branch.token branch.symbols nonempty
      indices.1 indices.2.1 indices.2.2.1 branch.code entry
      (by simpa only [branch.frame.segments] using es) (branch.frame.direction.trans forward) actualZero
      (by simpa only [branch.frame.segments] using cs) (by simpa only [branch.frame.segments] using ss)
      (by simpa only [branch.frame.registers] using lower) (by simpa only [branch.frame.registers] using upper)
      (by simpa only [keyboardEchoState,branch.frame.registers] using fields)
      (Or.inr indices.2.2.2) (by simpa only [branch.frame.registers] using tableSeparate)
      (fun missing => get_object_append_resources (appendResources missing) branch.frame) world
  exact ⟨steps,out,run,bios,get_object_intern_post branch.frame post,fun actual actualRun =>
    ⟨(allActual actual actualRun).1,get_object_intern_post branch.frame (allActual actual actualRun).2⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_branch_indices
#print axioms SectorLisp.X86.get_object_token_atom_execution
