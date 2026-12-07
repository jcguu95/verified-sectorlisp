import SectorLisp.X86.GetObjectCallerReadCases

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full atomic READ correspondence at the original pinned182 entry.
A computed finite non-opening scanner result and finite firmware supply give
an actual complete machine run. Every admitted actual first-caller-return
READ run under independent BIOS ABI has the SAME full semantic atomic post.
No scanner/return/dispatch/Intern segmentation is supplied in the inverse
direction. Initial conditional new-name bounds are rooted in original RAM.
General list READ remains explicitly covered only by the separate actual
branch/caller-tail theorem, not by this atomic correspondence. -/
theorem get_object_atom_procedure_correspondence {semantic : AssemblyLisp.EvalState}
    {before : State} {world : BiosWorld} {finish : Nat} {result : TokenScanResult}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result)
    (notOpening : result.token≠[40])
    (appendResources : firstInitialName result.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish result.token) :
    (∃ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      GetObjectAtomPost semantic before out after records finish result) ∧
    (∀ {count : Nat} {out : State} {after : BiosWorld} {events : List BiosEvent},
      BiosExecutionUntil (internCallerBoundary before) count before out world after events →
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      GetObjectAtomPost semantic before out after records finish result) := by
  refine ⟨get_object_atom_forward supply assumptions rep scan code entry room forward cs es ss lower upper
    fields tableSeparate zero observed notOpening appendResources,?_⟩
  intro count out after events run
  have allAppend : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token := by
    intro candidate candidateObserved candidateNonOpening missing
    have same : candidate=result := Option.some.inj (candidateObserved.symm.trans observed)
    subst candidate
    exact appendResources missing
  obtain ⟨computed,computedObserved,atomic⟩ := get_object_caller_atom_backward assumptions rep scan code entry room forward
    cs es ss lower upper fields tableSeparate zero allAppend run
  have same : computed=result := Option.some.inj (computedObserved.symm.trans observed)
  subst computed
  exact atomic notOpening

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_atom_procedure_correspondence
