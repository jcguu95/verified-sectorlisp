import SectorLisp.Intel8086.WaitHaltFetchControl

namespace SectorLisp.Intel8086
namespace WaitHaltActionFacts

/-- Inversion of the actual typed HLT action, rather than assuming its desired
architectural or device endpoint. Retirement mode is proved independently in
WaitHaltFetchControl. Empty data beats do not erase real fetch/admin history. -/
theorem actual_halt_action {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {selected : Option Segment} {length : Nat}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : ExecutionData.Action platform profiles selected length .halt
      before world beats after finalWorld) :
    beats = [] ∧ finalWorld = world ∧ after.flags = before.flags ∧
    after.ip = ControlFlow.nextIP before length := by
  refine ExecutionData.Action.rec
    (motive := fun instruction before world beats after finalWorld _ =>
      instruction = .halt → beats = [] ∧ finalWorld = world ∧ after.flags = before.flags ∧
        after.ip = ControlFlow.nextIP before length)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ action rfl
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro source before after world finalWorld beats data isHalt
    cases isHalt
  · intro destination before after world finalWorld beats data isHalt
    cases isHalt
  · intro source before after world finalWorld beats data isHalt
    cases isHalt
  · intro destination before after world finalWorld beats data isHalt
    cases isHalt
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro operation before after world finalWorld beats data isHalt
    cases isHalt
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro instruction before after world finalWorld beats data isHalt
    subst instruction
    cases data
  · intro before after world finalWorld beats data isHalt
    cases isHalt
  · intro operation width before after world finalWorld beats data isHalt
    cases isHalt
  · intro condition displacement before world isHalt
    cases isHalt
  · intro condition displacement before world isHalt
    cases isHalt
  · intro vector before world isHalt
    cases isHalt
  · intro before world isHalt
    cases isHalt
  · intro before world isHalt
    exact ⟨rfl, rfl, rfl, rfl⟩

end WaitHaltActionFacts
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.WaitHaltActionFacts.actual_halt_action
