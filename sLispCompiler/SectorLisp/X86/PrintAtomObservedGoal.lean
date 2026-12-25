import SectorLisp.X86.PrintObservedGoals
import SectorLisp.X86.PrintAtomReturn
import SectorLisp.X86.PrintAtomObservedFirstReturn

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The actual atom170 first-return theorem discharges the complete backward
object base goal, including the shared eight-byte return/heap frame and raw
name registers from the semantic input pair. No recursive machine IH or
selected output/count/AF is supplied. -/
theorem print_atom_observed_goal (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {offset : Nat} {name : List Byte} {registers : PrintRegisters}
    (lookup : names offset=some name) :
    PrintObjectObservedGoal context semantic names (.atom offset) registers
      (nameRegisters name registers) (nameRequests context name) 8 := by
  intro before world resources entry source bounded initial count out after events observed
  have named := resources.symbols offset name lookup
  have lower : 520≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨namePost,eventSound,cpu,bios⟩ :=
    print_atom_observed_first_return environment resources.code entry resources.cs resources.heap.ds
      resources.ss resources.direction lower resources.upper resources.context named.1 source named.2 observed
  have post : PrintReturnPost context 8 (nameRegisters name registers) (nameRequests context name)
      before out world after := by
    simpa only [initial] using print_name_return_post namePost
  exact ⟨post,eventSound,print_return_heap resources.heap post resources.upper,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_observed_goal
