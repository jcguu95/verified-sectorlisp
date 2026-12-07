import SectorLisp.AssemblyPrintRegisterFrame
import SectorLisp.X86.PrintListTailTyped

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The actual MOV AL32 preserves AH and DX. Its precise raw pair is kept;
it is not silently identified with the head's return pair. -/
theorem print_tail_register_pair {before out : State} (post : PrintListTailPost before out) :
    printRegistersOf out=
      ⟨replaceLow (before.regs .ax) (BitVec.ofNat 8 32),before.regs .dx⟩ := by
  change PrintRegisters.mk (out.regs .ax) (out.regs .dx)= _
  rw [post.accumulator,post.registers .dx (by decide) (by decide) (by decide)]

/-- The next actual PutChar produces the same raw pair despite AL32 written
by tail dispatch; the proof uses actual DX preservation. -/
theorem print_tail_put_character {before out : State} (post : PrintListTailPost before out) (byte : Byte) :
    putCharacter (printRegistersOf out) byte=putCharacter (printRegistersOf before) byte := by
  apply put_character_same_dx byte
  exact post.registers .dx (by decide) (by decide) (by decide)

/-- Cons-tail reentry uses the machine pair after MOV AL32. The finite pure
PrintList relation transports from the prior head pair with identical output,
using its proved initial-AX independence rather than normalizing machine AX. -/
theorem print_tail_list_semantics {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {before out : State} {address : Nat} {marker : Byte}
    {registers : PrintRegisters} {requests : List TeletypeRequest}
    (post : PrintListTailPost before out)
    (meaning : PrintList context semantic names address marker (printRegistersOf before) registers requests) :
    PrintList context semantic names address marker (printRegistersOf out) registers requests := by
  apply print_list_same_dx meaning
  exact post.registers .dx (by decide) (by decide) (by decide)

end SectorLisp.X86

#print axioms SectorLisp.X86.print_tail_register_pair
#print axioms SectorLisp.X86.print_tail_put_character
#print axioms SectorLisp.X86.print_tail_list_semantics
