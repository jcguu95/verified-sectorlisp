import SectorLisp.X86.GetObjectCallerTokenBranch
import SectorLisp.X86.GetObjectAtomSegmentedBackward

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Every actual complete READ first-caller-return computes its scanner
result. If that computed token is atomic, the SAME actual trace has the full
original-caller atomic READ post. All operational segments and Intern entry
are derived, not premises. Initial new-name resources apply only to computed
non-opening tokens absent from the initial table. The list case is retained
rather than excluded from the admitted full procedure traces. -/
theorem get_object_caller_atom_backward {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      (result.token≠[40] → ArchitectureCore.Steps count before out ∧
        BiosExecution count before out world after events ∧
        GetObjectAtomPost semantic before out after records finish result) := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_object_caller_token_branch assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
  refine ⟨result,observed,?_⟩
  intro notOpening
  have internEntry : middle.ip=189 := by
    simpa only [if_neg notOpening] using branch.entry
  have allAppend : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token := by
    intro candidate candidateObserved missing
    have same : candidate=result := Option.some.inj (candidateObserved.symm.trans observed)
    subst candidate
    exact appendResources result observed notOpening missing
  obtain ⟨atomicResult,atomicObserved,atomicNotOpening,steps,bios,post,tailEmpty⟩ :=
    get_object_atom_segmented_backward assumptions rep scan code entry room forward cs es ss lower upper
      fields tableSeparate zero allAppend scanRun suffixSteps dispatchSteps internEntry callerTail
  have same : atomicResult=result := Option.some.inj (atomicObserved.symm.trans observed)
  subst atomicResult
  have eventSame : events=scanEvents := by
    rw [eventOrder,tailEmpty,List.append_nil]
  rw [←cost] at steps bios
  rw [←eventSame] at bios
  exact ⟨steps,bios,post⟩

/-- Honest whole READ case split. Atomic executions satisfy the complete
semantic return post; opening-token executions expose their actual GetList288
entry, full branch representation and SAME remaining caller trace. No general
list READ correspondence is claimed by this intermediate theorem. -/
theorem get_object_caller_read_cases {semantic : AssemblyLisp.EvalState}
    {before out : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token records=none →
      GetObjectAppendResources semantic before (32768+4*semantic.data.next) finish candidate.token)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      ((result.token≠[40] ∧ GetObjectAtomPost semantic before out after records finish result) ∨
        (result.token=[40] ∧ ∃ (prefixCount remaining : Nat) (returned middle : State)
          (next : BiosWorld) (prefixEvents tailEvents : List BiosEvent),
          count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧ middle.ip=288 ∧
          BiosExecutionPrefix (internCallerBoundary before) prefixCount before middle world next prefixEvents ∧
          BiosExecutionUntil (internCallerBoundary before) remaining middle out next after tailEvents ∧
          GetObjectTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result)) := by
  obtain ⟨result,observed,atomic⟩ := get_object_caller_atom_backward assumptions rep scan code entry room forward
    cs es ss lower upper fields tableSeparate zero appendResources run
  refine ⟨result,observed,bios_until_steps run,bios_until_raw run,?_⟩
  by_cases opening : result.token=[40]
  · obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,branchResult,
        cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,branchObserved,
        tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
      get_object_caller_token_branch assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run
    have same : branchResult=result := Option.some.inj (branchObserved.symm.trans observed)
    subst branchResult
    have listEntry : middle.ip=288 := by
      simpa only [if_pos opening] using branch.entry
    exact Or.inr ⟨opening,scanCount+5,remaining,returned,middle,next,scanEvents,tailEvents,
      cost,eventOrder,listEntry,prefixRun,callerTail,branch⟩
  · exact Or.inl ⟨opening,(atomic opening).2.2⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_atom_backward
#print axioms SectorLisp.X86.get_object_caller_read_cases
