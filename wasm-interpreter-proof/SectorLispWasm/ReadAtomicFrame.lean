import SectorLispWasm.ReadObjectAtom
import SectorLispWasm.ScanPreserves

namespace SectorLisp.WasmBridge
open Wasm

/-- Preserve a smaller byte region using the actual proved larger-region frame. -/
theorem ScanPreserves.restrict {m m' : Memory} {low high : Nat}
    (frame : ScanPreserves m m' high) (bound : low≤high) : ScanPreserves m m' low :=
  fun address below=>frame address (Nat.lt_of_lt_of_le below bound)

/-- Actual intern either retains memory or writes at/above the old atom frontier.
Every byte strictly below that frontier is preserved in BOTH source name cases. -/
theorem intern_result_memory_preserves (m : Memory) (token : List X86.Byte)
    (records : List (Nat × List X86.Byte)) (finish : Nat)
    (room : X86.firstInitialName token records=none → finish+token.length+1≤lengthMem m) :
    ScanPreserves m (internResultMemory m token records finish) finish := by
  cases lookup : X86.firstInitialName token records with
  | some symbol => simpa only [internResultMemory,lookup] using ScanPreserves.refl m finish
  | none =>
    intro address below
    simpa only [internResultMemory,lookup] using
      internCreatedMemory_outside m finish token (room lookup) address (Or.inl below)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanPreserves.restrict
#print axioms SectorLisp.WasmBridge.intern_result_memory_preserves
