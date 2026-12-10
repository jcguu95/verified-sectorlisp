import SectorLisp.X86.GetObjectCallerCut
import SectorLisp.X86.GetObjectTokenEntryResources
import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem caller_until_nonempty {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬halt st) (run : BiosExecutionUntil halt count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- Initial CALL182 inversion requires only its actual operational guard.
The endpoint need not already be known to be118. The same original CPU
step supplies both a guarded prefix and the unmodified execution tail. -/
theorem get_object_caller_until_call {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=182) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining : Nat, count=1+remaining ∧
      BiosExecutionPrefix halt 1 before (getObjectTokenCall before) world world [] ∧
      BiosExecutionUntil halt remaining (getObjectTokenCall before) out world after events := by
  have consumed := fetch_runtime_prefix code 182 3 entry (by decide) (by decide)
  have decoded := get_object_token_call_certificate ((fetch before).drop 3)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,actualActive,first,tail⟩ :=
    bios_until_cpu_head decoded (caller_until_nonempty active run) run
  obtain ⟨auxiliary,same⟩ := get_object_token_call_actual code entry (ArchitectureCore.base_step_lift first)
  have fixed : RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 before=getObjectTokenCall before := rfl
  rw [same,fixed] at first tail
  exact ⟨remaining,by omega,bios_prefix_cpu_one active first world,tail⟩

/-- MOV86 inversion also uses the current guard instead of a successful
scanner endpoint. It derives the real empty scratch entry88 and retains the
same arbitrary first-stop tail and full memory/register initialization post. -/
theorem get_token_caller_until_enter {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=86) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining : Nat, count=1+remaining ∧
      BiosExecutionPrefix halt 1 before (getTokenEnter before) world world [] ∧
      BiosExecutionUntil halt remaining (getTokenEnter before) out world after events ∧
      GetTokenEnterPost before (getTokenEnter before) := by
  obtain ⟨auxiliary,remaining,cost,tail⟩ := get_token_until_cpu_head code .enter entry
    (caller_until_nonempty active run) run
  have fixed : RuntimeCore.execute auxiliary (getTokenSiteInstruction .enter) 2 before=getTokenEnter before := rfl
  simp only [getTokenSiteLength] at tail
  rw [fixed] at tail
  have entered := get_token_enter_execution code entry world
  have first : RuntimeCore.Step before (getTokenEnter before) :=
    ⟨false,get_token_site_step code .enter entry false⟩
  exact ⟨remaining,by omega,bios_prefix_cpu_one active first world,tail,entered.2.2.2.1⟩

/-- The real182 CALL and86 MOV cannot satisfy the READ caller-return
boundary. From initial Lisp/stack resources and ANY actual first118-or-caller
execution, extract both instructions, initialized empty-token loop resources
and the SAME tail at88. No endpoint118 assumption is used; the caller guard
is proved from actual SPorig−2 and the actual instruction IP. -/
theorem get_object_caller_loop_entry {semantic : AssemblyLisp.EvalState} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {finish count : Nat}
    {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (run : BiosExecutionUntil (getObjectScanOrCaller before) count before out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller before) 2 before
        (getTokenEnter (getObjectTokenCall before)) world world [] ∧
      BiosExecutionUntil (getObjectScanOrCaller before) remaining
        (getTokenEnter (getObjectTokenCall before)) out world after events ∧
      TokenLoopReady semantic (getTokenEnter (getObjectTokenCall before))
        (32768+4*semantic.data.next) [] records finish world.keys.length ∧
      (getTokenEnter (getObjectTokenCall before)).regs .sp=before.regs .sp-2 ∧
      ¬getObjectScanOrCaller before (getTokenEnter (getObjectTokenCall before)) := by
  have beforeActive : ¬getObjectScanOrCaller before before := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (182 : Word)≠118) (entry.symm.trans ip)
    · exact intern_caller_same_stack_active rfl caller
  obtain ⟨calledRemaining,callCost,callPrefix,callTail⟩ := get_object_caller_until_call code entry beforeActive run
  have prepared := get_object_token_entry_resources rep scan code entry forward cs es ss lower upper fields tableSeparate zero world
  have calledStack : (getObjectTokenCall before).regs .sp=before.regs .sp-2 := (get_object_token_call_registers before).1
  have calledActive : ¬getObjectScanOrCaller before (getObjectTokenCall before) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (86 : Word)≠118) (prepared.entry.symm.trans ip)
    · exact intern_caller_saved_stack_active calledStack caller
  obtain ⟨remaining,enterCost,enterPrefix,enterTail,enterPost⟩ :=
    get_token_caller_until_enter prepared.code prepared.entry calledActive callTail
  have ready := get_token_enter_ready prepared.representation prepared.symbols prepared.code enterPost room
    prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields prepared.tableSeparate
  have enteredStack : (getTokenEnter (getObjectTokenCall before)).regs .sp=before.regs .sp-2 :=
    (enterPost.registers .sp (by decide)).trans calledStack
  have enteredActive : ¬getObjectScanOrCaller before (getTokenEnter (getObjectTokenCall before)) := by
    intro hit
    rcases hit with ip | caller
    · exact (by decide : (88 : Word)≠118) (enterPost.entry.symm.trans ip)
    · exact intern_caller_saved_stack_active enteredStack caller
  have combined : BiosExecutionPrefix (getObjectScanOrCaller before) 2 before
      (getTokenEnter (getObjectTokenCall before)) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append callPrefix enterPrefix
  exact ⟨remaining,by omega,combined,enterTail,ready,enteredStack,enteredActive⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_until_call
#print axioms SectorLisp.X86.get_token_caller_until_enter
#print axioms SectorLisp.X86.get_object_caller_loop_entry
