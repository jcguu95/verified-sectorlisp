import SectorLisp.X86.GetObjectTokenAtomBridge
import SectorLisp.X86.InternProcedureCallerReturn

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- The actual atomic READ branch and arbitrary first-caller-return Intern
trace derive the complete ordered semantic result at the GetToken caller.
The result is not a premise. Dispatch preserves the operational stack
boundary, initial append resources and all heap/table/caller frames. -/
theorem get_object_token_atom_caller_return {semantic : AssemblyLisp.EvalState}
    {returned middle out : State} {world after : BiosWorld} {events : List BiosEvent} {count : Nat} {pending : Byte} {keys : List BiosKey}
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
    (run : BiosExecutionUntil (internCallerBoundary returned) count middle out world after events) :
    InternProcedurePost (keyboardEchoState semantic result.cache) returned out
      (32768+4*semantic.data.next) finish result.token records ∧ world=after ∧ events=[] := by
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
  have boundary : internCallerBoundary middle = internCallerBoundary returned := by
    funext current
    unfold internCallerBoundary
    rw [branch.frame.registers]
  have actualRun : BiosExecutionUntil (internCallerBoundary middle) count middle out world after events := by
    rw [boundary]
    exact run
  obtain ⟨post,worldSame,eventSame⟩ := intern_procedure_caller_return branch.representation branch.token branch.symbols
    nonempty indices.1 indices.2.1 indices.2.2.1 branch.code entry
    (by simpa only [branch.frame.segments] using es) (branch.frame.direction.trans forward) actualZero
    (by simpa only [branch.frame.segments] using cs) (by simpa only [branch.frame.segments] using ss)
    (by simpa only [branch.frame.registers] using lower) (by simpa only [branch.frame.registers] using upper)
    (by simpa only [keyboardEchoState,branch.frame.registers] using fields)
    (Or.inr indices.2.2.2) (by simpa only [branch.frame.registers] using tableSeparate)
    (fun missing => get_object_append_resources (appendResources missing) branch.frame) actualRun
  exact ⟨get_object_intern_post branch.frame post,worldSame,eventSame⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_token_atom_caller_return
