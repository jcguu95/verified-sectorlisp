import SectorLisp.X86.KeyboardContextTransportKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE-ONLY draft: no kernel check has been run.
   Cuts occur at interpreter boundaries. Each service remains the same
   AdmittedBiosCall, including its first-outer-IRET body and ABI/frame witness. -/

/-- A nonstopping prefix retaining the original halt guard and admission.
The endpoint is unrestricted so it can be followed by the original suffix. -/
inductive AdmittedBiosPrefix (Protected : Address → Prop) (halt : State → Prop) :
    Nat → State → State → BiosWorld → BiosWorld → List BiosEvent → Prop where
  | zero (st : State) (world : BiosWorld) :
      AdmittedBiosPrefix Protected halt 0 st st world world []
  | cpu {count : Nat} {st middle out : State} {world after : BiosWorld} {events : List BiosEvent} :
      ¬halt st → RuntimeCore.Step st middle → OutsideInterpreterWriteFrame st middle →
      AdmittedBiosPrefix Protected halt count middle out world after events →
      AdmittedBiosPrefix Protected halt (count+1) st out world after events
  | service {count firmwareCount : Nat} {st middle out : State} {world next after : BiosWorld}
      {event : BiosEvent} {events : List BiosEvent} :
      ¬halt st → AdmittedBiosCall Protected firmwareCount st middle world next event →
      AdmittedBiosPrefix Protected halt count middle out next after events →
      AdmittedBiosPrefix Protected halt (firmwareCount+count) st out world after (event::events)

/-- Cut one actual admitted first-stop execution at its first child boundary.
The child and suffix retain all CPU outside frames and the same service calls;
the extra prefix records the original halt guards before the cut. -/
theorem admitted_until_first_cut {Protected : Address → Prop} {halt childHalt : State → Prop}
    {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count st out world after events)
    (endpoint : childHalt out) :
    ∃ (prefixCount remaining : Nat) (middle : State) (next : BiosWorld)
      (prefixEvents tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      AdmittedBiosUntil Protected childHalt prefixCount st middle world next prefixEvents ∧
      AdmittedBiosPrefix Protected halt prefixCount st middle world next prefixEvents ∧
      AdmittedBiosUntil Protected halt remaining middle out next after tailEvents := by
  classical
  revert endpoint
  induction run with
  | done stopped =>
    intro endpoint
    exact ⟨0,0,_,_,[],[],rfl,rfl,.done endpoint,.zero _ _,.done stopped⟩
  | @cpu n before entered finish initial final observations active step frame tail ih =>
    intro endpoint
    by_cases current : childHalt before
    · exact ⟨0,n+1,before,initial,[],observations,by omega,rfl,.done current,.zero _ _,
        .cpu active step frame tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
        first,guarded,last⟩ := ih endpoint
      refine ⟨prefixCount+1,remaining,middle,next,prefixEvents,tailEvents,?_,eventOrder,
        .cpu current step frame first,.cpu active step frame guarded,last⟩
      omega
  | @service n serviceCount before entered finish initial nextWorld final event observations active call tail ih =>
    intro endpoint
    by_cases current : childHalt before
    · exact ⟨0,serviceCount+n,before,initial,[],event::observations,by omega,rfl,
        .done current,.zero _ _,.service active call tail⟩
    · obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
        first,guarded,last⟩ := ih endpoint
      refine ⟨serviceCount+prefixCount,remaining,middle,next,event::prefixEvents,tailEvents,?_,?_,
        .service current call first,.service active call guarded,last⟩
      · omega
      · simp only [eventOrder,List.cons_append]

/-- Retarget the same admitted path when its endpoint satisfies the child
boundary and the child boundary implies the original halt predicate. -/
theorem admitted_until_retarget {Protected : Address → Prop} {halt childHalt : State → Prop}
    {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count st out world after events)
    (included : ∀ state, childHalt state → halt state) (endpoint : childHalt out) :
    AdmittedBiosUntil Protected childHalt count st out world after events := by
  revert endpoint
  induction run with
  | done stopped => intro endpoint; exact .done endpoint
  | cpu active step frame tail ih =>
    intro endpoint
    exact .cpu (fun hit => active (included _ hit)) step frame (ih endpoint)
  | service active call tail ih =>
    intro endpoint
    exact .service (fun hit => active (included _ hit)) call (ih endpoint)

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.admitted_until_first_cut
#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.admitted_until_retarget

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/-- Compose a nonstopping admitted prefix with a first-stop suffix at the
same halt predicate. Every original guard, CPU frame and service call remains. -/
theorem AdmittedBiosPrefix.append_until {Protected : Address → Prop} {halt : State → Prop}
    {n m : Nat} {st middle out : State} {world next after : BiosWorld}
    {firstEvents secondEvents : List BiosEvent}
    (first : AdmittedBiosPrefix Protected halt n st middle world next firstEvents)
    (second : AdmittedBiosUntil Protected halt m middle out next after secondEvents) :
    AdmittedBiosUntil Protected halt (n+m) st out world after (firstEvents++secondEvents) := by
  induction first with
  | zero st world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu active step frame tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      AdmittedBiosUntil.cpu active step frame (ih second)
  | service active call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using
      AdmittedBiosUntil.service active call (ih second)

/-- Compatibility travels along the SAME guarded prefix. In particular, the
prefix obtained from first_cut supplies compatibility at the child-return
boundary, with its actual next world, before the original suffix is used. -/
theorem AdmittedBiosPrefix.compatible {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
    {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld}
    {events : List BiosEvent}
    (run : AdmittedBiosPrefix Protected halt count before out world after events)
    (initial : Compatible before world) : Compatible out after := by
  revert initial
  induction run with
  | zero st world =>
    intro initial
    exact initial
  | cpu active step frame tail ih =>
    intro initial
    exact ih (transport.cpu initial step frame)
  | service active call tail ih =>
    intro initial
    exact ih (transport.service initial call)

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.append_until
#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.compatible
