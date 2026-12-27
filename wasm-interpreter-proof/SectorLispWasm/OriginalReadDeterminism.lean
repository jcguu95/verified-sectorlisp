import SectorLispWasm.ReadCost

namespace SectorLisp.WasmBridge
open X86 AssemblyReader
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- The full ORIGINAL finite reader is functional, including exact returned
state, typed result, ordered BIOS events and tick cost. No machine run or
metadata/field normalization is assumed. -/
theorem original_read_cost_deterministic (context : ReaderContext)
    {st out : ReaderState} {value : Ptr} {events : List BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost) :
    ∀ (out' : ReaderState) (value' : Ptr) (events' : List BiosEvent) (cost' : Nat),
      ReadCost context st out' value' events' cost' → out=out' ∧ value=value' ∧ events=events' ∧ cost=cost' := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>∀ out' value' events' cost',
      ReadCost context st out' value' events' cost' → out=out' ∧ value=value' ∧ events=events' ∧ cost=cost')
    (motive_2:=fun token st out value events cost _=>∀ out' value' events' cost',
      ReadObjectCost context token st out' value' events' cost' → out=out' ∧ value=value' ∧ events=events' ∧ cost=cost')
    (motive_3:=fun st out value events cost _=>∀ out' value' events' cost',
      ReadListCost context st out' value' events' cost' → out=out' ∧ value=value' ∧ events=events' ∧ cost=cost')
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost scanned child ih out' value' events' cost' other
    cases other with
    | @token _ otherResult _ _ otherEvents otherCost otherScan otherChild =>
      have same:=Option.some.inj (scanned.symm.trans otherScan)
      cases same
      obtain ⟨rfl,rfl,rfl,rfl⟩:=ih out' value' otherEvents otherCost otherChild
      exact ⟨rfl,rfl,rfl,rfl⟩
  · intro st token different nonempty out' value' events' cost' other
    cases other <;> simp_all
  · intro st out value events cost child ih out' value' events' cost' other
    cases other with
    | atom different nonempty => exact False.elim (different rfl)
    | @opening _ _ _ otherEvents otherCost otherChild =>
      obtain ⟨rfl,rfl,rfl,rfl⟩:=ih out' value' events' otherCost otherChild
      exact ⟨rfl,rfl,rfl,rfl⟩
  · intro st result scanned closing out' value' events' cost' other
    cases other with
    | @nil _ otherResult otherScan otherClosing =>
      have same:=Option.some.inj (scanned.symm.trans otherScan)
      cases same
      exact ⟨rfl,rfl,rfl,rfl⟩
    | @cons _ otherResult _ _ _ _ _ _ _ _ otherScan otherDifferent otherHead otherTail =>
      have same:=Option.some.inj (scanned.symm.trans otherScan)
      cases same
      exact False.elim (otherDifferent closing)
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost
      scanned different headSource tailSource headIH tailIH out' value' events' cost' other
    cases other with
    | @nil _ otherResult otherScan otherClosing =>
      have same:=Option.some.inj (scanned.symm.trans otherScan)
      cases same
      exact False.elim (different otherClosing)
    | @cons _ otherResult otherHeadState otherTailState otherHead otherTail otherHeadEvents otherTailEvents
        otherHeadCost otherTailCost otherScan otherDifferent otherHeadSource otherTailSource =>
      have same:=Option.some.inj (scanned.symm.trans otherScan)
      cases same
      obtain ⟨rfl,rfl,rfl,rfl⟩:=headIH otherHeadState otherHead otherHeadEvents otherHeadCost otherHeadSource
      obtain ⟨rfl,rfl,rfl,rfl⟩:=tailIH otherTailState otherTail otherTailEvents otherTailCost otherTailSource
      exact ⟨rfl,rfl,rfl,rfl⟩

/-- Any two finite derivations of the original READ relation agree on the
complete returned state, typed pointer and ordered BIOS events. The finite
cost witnesses are obtained internally from the original relation. -/
theorem original_read_deterministic (context : ReaderContext)
    {st out out' : ReaderState} {value value' : Ptr}
    {events events' : List BiosEvent}
    (source : AssemblyReader.Read context st out value events)
    (other : AssemblyReader.Read context st out' value' events') :
    out = out' ∧ value = value' ∧ events = events' := by
  obtain ⟨cost, costed⟩ := read_cost_exists context source
  obtain ⟨cost', otherCosted⟩ := read_cost_exists context other
  obtain ⟨stateEq, valueEq, eventsEq, _⟩ :=
    original_read_cost_deterministic context costed out' value' events' cost' otherCosted
  exact ⟨stateEq, valueEq, eventsEq⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.original_read_cost_deterministic
#print axioms SectorLisp.WasmBridge.original_read_deterministic
