import SectorLisp.X86.RuntimeResourceBudget

namespace SectorLisp.X86.FirmwareAdmittedConsCapacityDraft

/-- SOURCE ONLY: recover the original CONS allocation capacity from its
resource constructor. No machine trace or extra capacity premise is supplied. -/
theorem runtime_apply_resource_cons_capacity
    {policy : AssemblyConcrete.StackPolicy} {limit reserve symbol : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeApplyResourceBudget policy limit input (.atom symbol)
      arguments environment output result events reserve)
    (kindCons : AssemblyLisp.builtinKind symbol = .cons) :
    input.eval.data.next+1 < 8192 := by
  cases budget with
  | resolve kind association recursive => cases (kindCons.symm.trans kind)
  | eq kind first second => cases (kindCons.symm.trans kind)
  | cons kind first second capacity => exact capacity
  | atom kind first => cases (kindCons.symm.trans kind)
  | car kind first field => cases (kindCons.symm.trans kind)
  | cdr kind first field => cases (kindCons.symm.trans kind)
  | read kind fetched fits localBounds => cases (kindCons.symm.trans kind)
  | print kind fetched fits => cases (kindCons.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedConsCapacityDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsCapacityDraft.runtime_apply_resource_cons_capacity
