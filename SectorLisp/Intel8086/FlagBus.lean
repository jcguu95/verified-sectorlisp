import SectorLisp.Intel8086.FlagData
import SectorLisp.Intel8086.FlagsImage
import SectorLisp.Intel8086.StackBus

namespace SectorLisp.Intel8086.FlagBus

open BusAccess OperandBus StackBus

/-- Printed2-32/2-33 and Figure2-32 specify AH bits7,6,4,2,0;
AH bits5,3,1 are explicitly undefined. Only those three bits are chosen.
This is not the later fixed 0x02 reserved-bit convention. -/
def lahfData (before : ArchitecturalState) (undefinedBits : Byte) : ArchitecturalState :=
  SectorLisp.X86.writeByteReg before .ah (BitVec.ofNat 8
    (FlagsImage.encode before.flags (BitVec.ofNat 16 undefinedBits.toNat)).toNat)

/-- Flag-word formatting is the shared root kernel. PUSHF and POPF perform
real stack bus transactions and retain the same external World sequence.
No handler availability, expected result, IP advancement or BIOS is assumed. -/
inductive Action {World : Type} (platform : Platform World) :
    FlagOperation → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | simple (operation : FlagOperation) (before after : ArchitecturalState) (world : World)
      (data : FlagData.simpleFlagData operation before = some after) :
      Action platform operation before world [] after world
  | lahf (before : ArchitecturalState) (undefinedBits : Byte) (world : World) :
      Action platform .lahf before world [] (lahfData before undefinedBits) world
  | pushf (before after : ArchitecturalState) (world finalWorld : World)
      (reservedImage : Word) (beats : List Beat)
      (push : PushWord platform before world (FlagsImage.encode before.flags reservedImage)
        beats after finalWorld) :
      Action platform .pushf before world beats after finalWorld
  | popf (before popped : ArchitecturalState) (world finalWorld : World)
      (image : Word) (beats : List Beat)
      (pop : PopWord platform before world image beats popped finalWorld) :
      Action platform .popf before world beats
        {popped with flags := FlagsImage.decode image} finalWorld

/-- STI recognition shadow and POPF trap recognition are root-controller
transitions. This data relation changes precisely the requested flag state. -/
theorem lahf_flags (before : ArchitecturalState) (undefinedBits : Byte) :
    (lahfData before undefinedBits).flags = before.flags := rfl

theorem pushf_flags {World : Type} {platform : Platform World}
    {before after : ArchitecturalState} {world finalWorld : World}
    {reservedImage : Word} {beats : List Beat}
    (push : PushWord platform before world (FlagsImage.encode before.flags reservedImage)
      beats after finalWorld) : after.flags = before.flags := (pushWord_frame push).2.1

end SectorLisp.Intel8086.FlagBus

#print axioms SectorLisp.Intel8086.FlagBus.lahf_flags
#print axioms SectorLisp.Intel8086.FlagBus.pushf_flags
