import SectorLisp.X86.GetObjectTokenBackward
import SectorLisp.X86.GetObjectTokenDispatchBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Every actual READ scan/return/dispatch segment reaching Intern189 has
a computed non-opening token and the full branch representation. The token
and non-opening condition are outputs, while the supplied run consists solely
of actual CPU/BIOS transitions and explicit procedure boundaries. -/
theorem get_object_token_branch_backward {semantic : AssemblyLisp.EvalState}
    {before stopped returned middle : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    (suffixRun : ArchitectureCore.Steps 3 stopped returned)
    (branchRun : ArchitectureCore.Steps 2 returned middle) (internEntry : middle.ip=189) :
    ∃ result, ArchitectureCore.Steps (count+5) before middle ∧
      BiosExecution (count+5) before middle world after events ∧
      scanToken (readByteReg before .dl) [] world.keys=some result ∧ result.token≠[40] ∧
      GetObjectTokenBranchPost semantic returned middle (32768+4*semantic.data.next) records finish result ∧
      GetTokenScanReturnPost semantic (getObjectTokenCall before) stopped returned after
        (32768+4*semantic.data.next) records finish result ∧ returned.regs .sp=before.regs .sp := by
  obtain ⟨result,steps,bios,observed,tokenPost,returnedIp,returnedStack,classification,nonempty,lastKey⟩ :=
    get_object_token_backward assumptions rep scan code entry room forward cs es ss lower upper
      fields tableSeparate zero run suffixRun
  have dispatch := get_object_dispatch_execution tokenPost.code returnedIp after
  have facts := dispatch.2.2.2.2 middle branchRun
  have branch := get_object_token_dispatch_post tokenPost classification facts.2.2 facts.2.1
  have notOpening : result.token≠[40] := by
    intro singleton
    have wrong : middle.ip=288 := by simpa only [if_pos singleton] using branch.entry
    exact (by decide : (288 : Word)≠189) (wrong.symm.trans internEntry)
  have fullRun : BiosExecution (count+5) before middle world after events := by
    simpa only [Nat.add_assoc,List.append_nil] using bios_execution_append bios facts.1
  exact ⟨result,bios_execution_steps fullRun,fullRun,observed,notOpening,branch,tokenPost,returnedStack⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_branch_backward
