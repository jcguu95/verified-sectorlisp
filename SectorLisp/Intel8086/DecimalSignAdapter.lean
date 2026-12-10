import SectorLisp.Intel8086.DecimalAction
import SectorLisp.Intel8086.BusAccess

namespace SectorLisp.Intel8086.DecimalSignAdapter

/-- DAA follows printed2-36 prose (undefined OF), not the contradictory X
in the reference-table OF column. This authority is named explicitly and
is not an additional free affected flag outside the existing kernel. -/
inductive DaaOverflowAuthority where
  | proseUndefined

def daaAuthority : DaaOverflowAuthority := .proseUndefined

/-- AAM's reported SF/ZF result width remains explicit documentary profile
selection. It is not a caller-provided expected state or independently chosen
value for a defined flag. All other affected/undefined fields are determined
by the existing actual-byte DecimalAction relation. -/
structure SourceProfile where
  aamResultWidth : DecimalAction.AamResultWidth

/-- Eight typed adjust forms: AAA/DAA/AAS/DAS/AAM/AAD/CBW/CWD.
These register-only data effects make no bus access or World change. Invalid
BCD input uses only the existing bounded affected AL/AH/status choices;
AAD clears AH even there. No success state or extra validity premise is added.
Default nextIP, opcode-prefix validity and timing belong to root control. -/
def Action {World : Type} (profile : SourceProfile) :
    Instruction → ArchitecturalState → World → List BusAccess.Beat →
      ArchitecturalState → World → Prop
  | .adjust operation, before, world, beats, after, finalWorld =>
      DecimalAction.Action operation profile.aamResultWidth before after ∧
      beats = [] ∧ finalWorld = world
  | _, _, _, _, _, _ => False

/-- Use the actual decoded typed instruction. AAM's fixed base10 encoding
is the documented instruction form, not an arbitrary immediate-zero base;
this typed adapter introduces no modern generalized D4-immediate semantics. -/
def OfDecoded {World : Type} (profile : SourceProfile) (decoded : Decoded)
    (before : ArchitecturalState) (world : World) (beats : List BusAccess.Beat)
    (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action profile decoded.instruction before world beats after finalWorld

theorem preserves_unaffected {World : Type} {profile : SourceProfile}
    {operation : AdjustOperation} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action profile (.adjust operation) before world beats after finalWorld) :
    after.memory = before.memory ∧ after.segments = before.segments ∧
    after.ip = before.ip ∧ after.flags.direction = before.flags.direction ∧
    after.flags.interrupt = before.flags.interrupt ∧ after.flags.trap = before.flags.trap :=
  DecimalAction.Action_preserves_unaffected operation profile.aamResultWidth before after action.1

theorem no_bus_world_change {World : Type} {profile : SourceProfile}
    {operation : AdjustOperation} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action profile (.adjust operation) before world beats after finalWorld) :
    beats = [] ∧ finalWorld = world := action.2

theorem cbw_action {World : Type} (profile : SourceProfile)
    (before : ArchitecturalState) (world : World) :
    Action profile (.adjust .cbw) before world [] (SignExtension.cbwData before) world :=
  ⟨rfl,rfl,rfl⟩

theorem cwd_action {World : Type} (profile : SourceProfile)
    (before : ArchitecturalState) (world : World) :
    Action profile (.adjust .cwd) before world [] (SignExtension.cwdData before) world :=
  ⟨rfl,rfl,rfl⟩

end SectorLisp.Intel8086.DecimalSignAdapter

#print axioms SectorLisp.Intel8086.DecimalSignAdapter.preserves_unaffected
#print axioms SectorLisp.Intel8086.DecimalSignAdapter.no_bus_world_change
#print axioms SectorLisp.Intel8086.DecimalSignAdapter.cbw_action
#print axioms SectorLisp.Intel8086.DecimalSignAdapter.cwd_action
