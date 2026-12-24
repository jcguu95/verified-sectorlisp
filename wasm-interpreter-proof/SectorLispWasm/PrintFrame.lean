import SectorLispWasm.NameArguments

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual print ticks modify fuel3/steps4 and preserve the heap-count global1. -/
theorem print_tick_count (env : PrintRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) :
    (printTickStore env s fuel steps).globals[1]? = s.globals[1]? := by
  simp [printTickStore,tickStore,writeGlobal]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_tick_count
