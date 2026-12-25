import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract the first operational stop from one finite actual execution whose
endpoint stops. Both pieces retain that execution's CPU and finite BIOS
witnesses, exact counts, worlds and event partition. The boundary is checked
at interpreter states, consistently with BiosExecutionUntil; arbitrary
firmware-internal IPs are not treated as interpreter returns. -/
theorem bios_execution_first_stop {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecution count st out world after events) (endpoint : halt out) :
    ∃ (prefixCount remaining : Nat) (middle : State) (next : BiosWorld)
      (prefixEvents tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      BiosExecutionUntil halt prefixCount st middle world next prefixEvents ∧
      BiosExecution remaining middle out next after tailEvents := by
  classical
  revert endpoint
  induction run with
  | zero st world =>
    intro endpoint
    exact ⟨0,0,st,world,[],[],rfl,rfl,.done endpoint,.zero st world⟩
  | @cpu n before entered finish initial final observations step tail ih =>
    intro endpoint
    by_cases current : halt before
    · exact ⟨0,n+1,before,initial,[],observations,(Nat.zero_add _).symm,rfl,.done current,.cpu step tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,last⟩ := ih endpoint
      refine ⟨prefixCount+1,remaining,middle,next,prefixEvents,tailEvents,?_,eventOrder,
        .cpu current step first,last⟩
      omega
  | @service n serviceCount before entered finish initial nextWorld final event observations call tail ih =>
    intro endpoint
    by_cases current : halt before
    · exact ⟨0,serviceCount+n,before,initial,[],event::observations,(Nat.zero_add _).symm,rfl,.done current,.service call tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,last⟩ := ih endpoint
      refine ⟨serviceCount+prefixCount,remaining,middle,next,event::prefixEvents,tailEvents,?_,?_,
        .service current call first,last⟩
      · omega
      · simp only [eventOrder,List.cons_append]

/-- The first stop exposes its own exact actual architecture/Bios execution
and never exceeds the original instruction count. The final state and world
are extracted from the finite witness, not given as success postconditions. -/
theorem bios_execution_first_stop_exists {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecution count st out world after events) (endpoint : halt out) :
    ∃ (firstCount : Nat) (firstOut : State) (firstWorld : BiosWorld) (firstEvents : List BiosEvent),
      firstCount≤count ∧ BiosExecutionUntil halt firstCount st firstOut world firstWorld firstEvents ∧
      ArchitectureCore.Steps firstCount st firstOut ∧
      BiosExecution firstCount st firstOut world firstWorld firstEvents := by
  obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,last⟩ :=
    bios_execution_first_stop run endpoint
  exact ⟨prefixCount,middle,next,prefixEvents,by omega,first,bios_until_steps first,bios_until_raw first⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_execution_first_stop
#print axioms SectorLisp.X86.bios_execution_first_stop_exists
