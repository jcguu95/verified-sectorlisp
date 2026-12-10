import SectorLisp.Intel8086.StackBus

namespace SectorLisp.Intel8086.ReturnBus

open BusAccess OperandBus StackBus RegisterTransfer

/-- Printed2-45: pop IP, then for intersegment RET pop CS, then add the
encoded optional pop value to SP. Every stack access is a real bus response;
no expected saved return word or successful caller is a premise. -/
inductive Action {World : Type} (platform : Platform World) :
    Instruction → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | near (before popped : ArchitecturalState) (world after : World)
      (offset adjustment : Word) (beats : List Beat)
      (pop : PopWord platform before world offset beats popped after) :
      Action platform (.returnNear adjustment) before world beats
        (SectorLisp.X86.setReg (SectorLisp.X86.setIp popped offset)
          .sp (popped.regs .sp + adjustment)) after
  | far (before first second : ArchitecturalState) (world middle after : World)
      (offset segment adjustment : Word) (popIP popCS : List Beat)
      (firstPop : PopWord platform before world offset popIP first middle)
      (secondPop : PopWord platform (SectorLisp.X86.setIp first offset)
        middle segment popCS second after) :
      Action platform (.returnFar adjustment) before world (popIP ++ popCS)
        (SectorLisp.X86.setReg (movToSegmentData second .cs segment)
          .sp (second.regs .sp + adjustment)) after

/-- The actual decoded instruction selects near/far and its encoded pop value.
RET does not save or use fall-through nextIP. Queue replacement after IP/CS
changes and arbitration/interrupt recognition belong to the root controller. -/
def OfDecoded {World : Type} (platform : Platform World) (decoded : Decoded)
    (before : ArchitecturalState) (world : World) (beats : List Beat)
    (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action platform decoded.instruction before world beats after finalWorld

/-- Natural16-bit wrapping, with no successful-return SP endpoint premise. -/
theorem pop_sp {World : Type} {platform : Platform World}
    {before popped : ArchitecturalState} {world after : World}
    {value : Word} {beats : List Beat}
    (pop : PopWord platform before world value beats popped after) :
    popped.regs .sp = before.regs .sp + 2 := by
  cases pop
  rfl

end SectorLisp.Intel8086.ReturnBus

#print axioms SectorLisp.Intel8086.ReturnBus.pop_sp
