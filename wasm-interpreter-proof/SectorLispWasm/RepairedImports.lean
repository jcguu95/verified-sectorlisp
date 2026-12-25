import SectorLispWasm.RepairedShape
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedInitialization
open Wasm
/-- Five canonical modeled host closures. Their behavior remains the existing
explicit browser-host contract; this is not an engine correctness theorem. -/
def hostStore : StoreRecord :=
  ⟨[.funcHost (.tf [] [.i32]) (.hostfuncidx 0),
    .funcHost (.tf [.i32] []) (.hostfuncidx 1),
    .funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2),
    .funcHost (.tf [.i32] []) (.hostfuncidx 3),
    .funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)],[],[],[]⟩
def imports : List VExt := [.func (.funcidx 0),.func (.funcidx 1),.func (.funcidx 2),
  .func (.funcidx 3),.func (.funcidx 4)]
/-- Every actual ordered import has a concrete, correctly typed host closure. -/
theorem imports_typed : Wasm.List.Forall₂ (ExternalTyping hostStore) imports moduleType.imports := by
  rw [module_import_types]
  refine .cons (ExternalTyping.func _ 0 _ _ (by decide) rfl rfl) ?_
  refine .cons (ExternalTyping.func _ 1 _ _ (by decide) rfl rfl) ?_
  refine .cons (ExternalTyping.func _ 2 _ _ (by decide) rfl rfl) ?_
  refine .cons (ExternalTyping.func _ 3 _ _ (by decide) rfl rfl) ?_
  exact .cons (ExternalTyping.func _ 4 _ _ (by decide) rfl rfl) .nil
/-- Actual global initializer values, prior to optional browser configuration
and the separate run36 scratch warm-up. -/
def globalValues : List Wasm.Value :=
  [.int32 0,.int32 0,.int32 478,.int32 1000000,.int32 0,.int32 1000000,
   .int32 32768,.int32 0,.int32 0,.int32 0,.int32 0,.int32 0]
/-- Instantiate constant global expressions in ANY store/instance; no guessed
post-state or future execution is assumed. -/
theorem globals_evaluate (inst : Instance) (s : StoreRecord) :
    InstantiateGlobals inst s module globalValues := by
  rw [InstantiateGlobals,module_globals]
  exact .cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.cons .refl (.nil))))))))))))
/-- The module contains no element offset expressions. -/
theorem elements_evaluate (inst : Instance) (s : StoreRecord) :
    InstantiateElem inst s module [] := by
  unfold InstantiateElem
  rw [module_no_start_elements.2]
  exact .nil
def dataOffsets : List AddressOperand := [.i32 0,.i32 32768,.i32 65536]
/-- All THREE actual data offsets evaluate as constant i32 expressions. -/
theorem data_evaluate (inst : Instance) (s : StoreRecord) :
    InstantiateData inst s module dataOffsets := by
  unfold InstantiateData dataOffsets
  change Wasm.List.Forall₂ _ [_,_,_] [_,_,_]
  exact .cons .refl (.cons .refl (.cons .refl .nil))
end SectorLisp.WasmBridge.RepairedInitialization

#print axioms SectorLisp.WasmBridge.RepairedInitialization.imports_typed
#print axioms SectorLisp.WasmBridge.RepairedInitialization.globals_evaluate
#print axioms SectorLisp.WasmBridge.RepairedInitialization.elements_evaluate
#print axioms SectorLisp.WasmBridge.RepairedInitialization.data_evaluate
