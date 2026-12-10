import SectorLisp.X86.GetListTokenBackward
import SectorLisp.X86.GetListEmptyForward

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual GetList scanner, observed return/dispatch and ANY first-caller
NIL tail derive the closing token and complete original-caller empty-list
post. The shared NIL tail budget is forced to two instructions. No computed
token, semantic result, finite BIOS supply or successful post is a premise.
Extraction of these segments from ONE whole GetList trace is separate. -/
theorem get_list_empty_segmented_backward {semantic : AssemblyLisp.EvalState}
    {before stopped returned middle out : State} {world after final : BiosWorld}
    {finish count nilCount : Nat} {records : List (Nat × List Byte)}
    {events nilEvents : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped returned)
    (branchRun : ArchitectureCore.Steps 2 returned middle) (nilEntry : middle.ip=371)
    (nilRun : BiosExecutionUntil (internCallerBoundary before) nilCount middle out after final nilEvents) :
    ∃ result : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some result ∧ result.token=[41] ∧
      nilCount=2 ∧ ArchitectureCore.Steps (count+7) before out ∧
      BiosExecution (count+7) before out world final events ∧
      GetListEmptyPost semantic before out final records finish result ∧ nilEvents=[] := by
  obtain ⟨result,tokenSteps,tokenBios,observed,tokenPost,returnedEntry,returnedStack,classification,nonempty,lastKey⟩ :=
    get_list_token_backward assumptions rep scan code entry room forward cs es ss lower upper fields tableSeparate zero run suffixRun
  have dispatch := get_list_dispatch_execution tokenPost.code returnedEntry after
  have facts := dispatch.2.2.2.2 middle branchRun
  have branch := get_list_token_dispatch_post tokenPost classification facts.2.2 facts.2.1
  have closing : result.token=[41] := by
    by_cases close : result.token=[41]
    · exact close
    · have wrong : middle.ip=295 := by simpa only [if_neg close] using branch.entry
      exact False.elim ((by decide : (295 : Word)≠371) (wrong.symm.trans nilEntry))
  have middleStack : middle.regs .sp=before.regs .sp :=
    (congrFun branch.frame.registers .sp).trans returnedStack
  obtain ⟨nilCountEqual,worldSame,eventEmpty,auxiliary,outSame,nilPost⟩ :=
    get_list_nil_caller_return branch.representation branch.code nilEntry middleStack nilRun
  subst final
  subst nilEvents
  have post := get_list_empty_post tokenPost branch nilPost entry ss lower upper returnedStack
  have fullRun : BiosExecution (count+7) before out world after events := by
    rw [nilCountEqual] at nilRun
    simpa only [Nat.add_assoc,List.append_nil,List.nil_append] using
      bios_execution_append tokenBios (bios_execution_append facts.1 (bios_until_raw nilRun))
  exact ⟨result,observed,closing,nilCountEqual,bios_execution_steps fullRun,fullRun,post,rfl⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_empty_segmented_backward
