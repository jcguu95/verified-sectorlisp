import SectorLisp.AssemblyPrint

namespace SectorLisp.AssemblyPrinter

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- PutChar overwrites AH/AL and finally exchanges DX/AX. Its raw result
depends on the incoming DX and submitted byte, independently of incoming AX. -/
theorem put_character_same_dx {original replacement : PrintRegisters} (byte : Byte)
    (same : replacement.dx=original.dx) : putCharacter replacement byte=putCharacter original byte := by
  unfold putCharacter
  rw [same]

/-- Every finite list constructor first puts its marker. Replacing incoming
AX while retaining DX therefore preserves the entire list result and output.
This statement is deliberately for lists, not general empty atom names. -/
theorem print_list_same_dx {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {original replacement out : PrintRegisters}
    {requests : List TeletypeRequest}
    (meaning : PrintList context semantic names address marker original out requests)
    (same : replacement.dx=original.dx) :
    PrintList context semantic names address marker replacement out requests := by
  have pair := put_character_same_dx marker same
  cases meaning with
  | proper fetched printed =>
    exact .proper fetched (by rw [pair]; exact printed)
  | cons fetched printed remainder =>
    exact .cons fetched (by rw [pair]; exact printed) remainder
  | dotted fetched nonzero printed remainder =>
    exact .dotted fetched nonzero (by rw [pair]; exact printed) remainder

theorem print_list_same_dx_iff {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {address : Nat} {marker : Byte} {original replacement out : PrintRegisters}
    {requests : List TeletypeRequest} (same : replacement.dx=original.dx) :
    PrintList context semantic names address marker replacement out requests ↔
      PrintList context semantic names address marker original out requests := by
  constructor
  · intro meaning
    exact print_list_same_dx meaning same.symm
  · intro meaning
    exact print_list_same_dx meaning same

end SectorLisp.AssemblyPrinter

#print axioms SectorLisp.AssemblyPrinter.put_character_same_dx
#print axioms SectorLisp.AssemblyPrinter.print_list_same_dx
#print axioms SectorLisp.AssemblyPrinter.print_list_same_dx_iff
