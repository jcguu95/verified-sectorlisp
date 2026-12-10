import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Split one actual first-stop execution at the first interpreter boundary
satisfying cut. The endpoint-cut premise states only operational reachability.
Both pieces retain the original CPU steps, finite BIOS witnesses, external
world and ordered event lists. The original halt guard is preserved before
the cut; no alternate successful execution is constructed or substituted. -/
theorem bios_until_first_cut {halt cut : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionUntil halt count st out world after events) (endpoint : cut out) :
    ∃ (prefixCount remaining : Nat) (middle : State) (next : BiosWorld)
      (prefixEvents tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      BiosExecutionUntil cut prefixCount st middle world next prefixEvents ∧
      BiosExecutionPrefix halt prefixCount st middle world next prefixEvents ∧
      BiosExecutionUntil halt remaining middle out next after tailEvents := by
  classical
  revert endpoint
  induction run with
  | done stopped =>
    intro endpoint
    exact ⟨0,0,_,_,[],[],rfl,rfl,.done endpoint,.zero _ _,.done stopped⟩
  | @cpu n before entered finish initial final observations active step tail ih =>
    intro endpoint
    by_cases current : cut before
    · exact ⟨0,n+1,before,initial,[],observations,by omega,rfl,.done current,.zero _ _,.cpu active step tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ := ih endpoint
      refine ⟨prefixCount+1,remaining,middle,next,prefixEvents,tailEvents,?_,eventOrder,
        .cpu current step first,.cpu active step guarded,last⟩
      omega
  | @service n serviceCount before entered finish initial nextWorld final event observations active call tail ih =>
    intro endpoint
    by_cases current : cut before
    · exact ⟨0,serviceCount+n,before,initial,[],event::observations,by omega,rfl,.done current,.zero _ _,
        .service active call tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ := ih endpoint
      refine ⟨serviceCount+prefixCount,remaining,middle,next,event::prefixEvents,tailEvents,?_,?_,
        .service current call first,.service active call guarded,last⟩
      · omega
      · simp only [eventOrder,List.cons_append]

/-- Retarget a first-stop run to a smaller operational boundary, when its
actual endpoint satisfies that boundary. Original guards imply every new
guard, so CPU/firmware/event witnesses remain unchanged. -/
theorem bios_until_retarget {halt cut : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionUntil halt count st out world after events)
    (included : ∀ state, cut state → halt state) (endpoint : cut out) :
    BiosExecutionUntil cut count st out world after events := by
  revert endpoint
  induction run with
  | done stopped => intro endpoint; exact .done endpoint
  | cpu active step tail ih =>
    intro endpoint
    exact .cpu (fun hit => active (included _ hit)) step (ih endpoint)
  | service active call tail ih =>
    intro endpoint
    exact .service (fun hit => active (included _ hit)) call (ih endpoint)

/-- The same extraction exposes architecture and BIOS erasures, including
exact additive instruction counts and the preserved event partition. -/
theorem bios_until_first_cut_execution {halt cut : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionUntil halt count st out world after events) (endpoint : cut out) :
    ∃ (prefixCount remaining : Nat) (middle : State) (next : BiosWorld)
      (prefixEvents tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧ cut middle ∧
      BiosExecutionUntil cut prefixCount st middle world next prefixEvents ∧
      BiosExecutionUntil halt remaining middle out next after tailEvents ∧
      ArchitectureCore.Steps prefixCount st middle ∧ ArchitectureCore.Steps remaining middle out ∧
      BiosExecution prefixCount st middle world next prefixEvents ∧
      BiosExecution remaining middle out next after tailEvents := by
  obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut run endpoint
  exact ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,bios_until_stopped first,
    first,last,bios_until_steps first,bios_until_steps last,bios_until_raw first,bios_until_raw last⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.bios_until_first_cut
#print axioms SectorLisp.X86.bios_until_first_cut_execution
#print axioms SectorLisp.X86.bios_until_retarget
