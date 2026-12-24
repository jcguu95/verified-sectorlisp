import SectorLispWasm.NameArguments

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual print ticks modify fuel3/steps4 and preserve the heap-count global1. -/
theorem print_tick_count (env : PrintRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) :
    (printTickStore env s fuel steps).globals[1]? = s.globals[1]? := by
  simp [printTickStore,tickStore,writeGlobal]

/-- Actual PRINT changes only fuel3/steps4; all memory instances and other globals
remain exactly the caller's. This is a derived postcondition, never an entry premise. -/
structure PrintStoreFrame (s out : StoreRecord) : Prop where
  globals : ∀ index, index≠3 → index≠4 → out.globals[index]?=s.globals[index]?
  mems : out.mems=s.mems

theorem PrintStoreFrame.refl (s : StoreRecord) : PrintStoreFrame s s := by constructor <;> intros <;> rfl

theorem PrintStoreFrame.trans {s middle out : StoreRecord} (first : PrintStoreFrame s middle)
    (second : PrintStoreFrame middle out) : PrintStoreFrame s out := by
  exact ⟨fun index fuel steps=>(second.globals index fuel steps).trans (first.globals index fuel steps),second.mems.trans first.mems⟩

theorem PrintStoreFrame.tick (env : PrintRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) :
    PrintStoreFrame s (printTickStore env s fuel steps) := by
  refine ⟨?_,rfl⟩
  intro index differentFuel differentSteps
  unfold printTickStore tickStore
  rw [global_write_other _ _ _ _ _ differentSteps.symm,global_write_other _ _ _ _ _ differentFuel.symm]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_tick_count

#print axioms SectorLisp.WasmBridge.PrintStoreFrame.refl
#print axioms SectorLisp.WasmBridge.PrintStoreFrame.trans
#print axioms SectorLisp.WasmBridge.PrintStoreFrame.tick
