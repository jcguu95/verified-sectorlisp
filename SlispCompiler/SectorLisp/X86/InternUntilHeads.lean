import SectorLisp.X86.InternSites
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Invert an arbitrary positive execution at any actual Intern site;
the actual next state, same world and exact remaining trace are retained. -/
theorem intern_trace_cpu_head {count : Nat} {st out : State} {world after : BiosWorld}
    {events : List BiosEvent} (code : RuntimeCodeLoaded st) (site : InternSite)
    (entry : st.ip=BitVec.ofNat 16 (internSiteOffset site)) (nonempty : count≠0)
    (run : BiosExecution count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+1 ∧
      BiosExecution remaining (RuntimeCore.execute auxiliary (internSiteInstruction site)
        (internSiteLength site) st) out world after events := by
  obtain ⟨remaining,middle,equal,first,tail⟩ :=
    bios_execution_cpu_head (intern_site_decode code site entry) nonempty run
  obtain ⟨auxiliary,same⟩ := intern_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,equal,tail⟩

/-- Boundary guards and the very same first-return tail survive inversion;
no independently selected prefix or successful semantic result is assumed. -/
theorem intern_until_cpu_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : InternSite)
    (entry : st.ip=BitVec.ofNat 16 (internSiteOffset site)) (nonempty : count≠0)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+1 ∧ ¬halt st ∧
      BiosExecutionUntil halt remaining (RuntimeCore.execute auxiliary (internSiteInstruction site)
        (internSiteLength site) st) out world after events := by
  obtain ⟨remaining,middle,equal,active,first,tail⟩ :=
    bios_until_cpu_head (intern_site_decode code site entry) nonempty run
  obtain ⟨auxiliary,same⟩ := intern_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,equal,active,tail⟩

/-- Caller depth is an operational boundary, independent of the return IP
and of the semantic result. Internal POP/RET stages must still be proved. -/
def internCallerBoundary (original : State) (current : State) : Prop :=
  current.regs .sp=original.regs .sp+2

/-- Any positive finite first-return execution already at the actual RET222
has exactly one remaining instruction. Its endpoint is the actual RAM-loaded
return state, even when that return IP lies inside the Intern code interval. -/
theorem intern_until_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=222)
    (stack : st.regs .sp=original.regs .sp) (nonempty : count≠0)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=1 ∧ out=execute .ret 1 st ∧ world=after ∧ events=[] ∧
      out.ip=loadWord st .ss (st.regs .sp) ∧ out.regs .sp=original.regs .sp+2 := by
  obtain ⟨auxiliary,remaining,equal,active,tail⟩ :=
    intern_until_cpu_head code .returnCaller entry nonempty run
  have stopped : internCallerBoundary original
      (RuntimeCore.execute auxiliary (internSiteInstruction .returnCaller)
        (internSiteLength .returnCaller) st) := by
    change st.regs .sp+2=original.regs .sp+2
    rw [stack]
  obtain ⟨zero,same,worldSame,eventSame⟩ := bios_until_at_stop tail stopped
  have countOne : count=1 := by omega
  have output : out=execute .ret 1 st := same.symm
  refine ⟨countOne,output,worldSame,eventSame,?_,?_⟩
  · rw [output]
    rfl
  · rw [output]
    change st.regs .sp+2=original.regs .sp+2
    rw [stack]

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_trace_cpu_head
#print axioms SectorLisp.X86.intern_until_cpu_head
#print axioms SectorLisp.X86.intern_until_return
