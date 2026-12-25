import SectorLispWasm.RepairedValidation
import SectorLispWasm.InterpreterLayout
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedInitialization
open Wasm
/-- Exact complete module counts, including all native functions and imports. -/
theorem module_counts :
    (module.types.length,module.funcs.length,module.tables.length,module.mems.length,
      module.globals.length,module.elem.length,module.data.length,module.imports.length,module.exports.length)
      =(9,32,1,1,12,0,3,5,15) := by rfl
/-- Actual Core memory address width and both limits; not a guessed runtime profile. -/
theorem module_memory : module.mems=[⟨.i32,⟨1,some 2048⟩⟩] := by decide_cbv
/-- Whole decoding connects the actual declarations to the earlier global model. -/
theorem module_globals : module.globals=InterpreterLayout.globals.toList := by decide_cbv
theorem module_tables : module.tables=InterpreterLayout.tables.toList := by decide_cbv
/-- Empty element initialization and absence of an implicit start function. -/
theorem module_no_start_elements : module.start=none ∧ module.elem=[] := by decide_cbv
/-- Exact data payload sizes, including the empty segment at the first-page boundary. -/
theorem module_data_sizes : module.data.map (fun d=>d.init.length)=[478,48,0] := by decide_cbv
theorem module_data_offsets : module.data.map (fun d=>d.offset)=
    [[.const (.int32 0)],[.const (.int32 32768)],[.const (.int32 65536)]] := by decide_cbv
/-- The canonical host closure signatures, in actual import order. -/
def hostTypes : List FunctionType :=
  [.tf [] [.i32],.tf [.i32] [],.tf [.i32,.i32,.i32,.i32] [],.tf [.i32] [],.tf [.i32,.i32] []]
theorem module_import_types : moduleType.imports=hostTypes.map ExternT.func := by decide_cbv
end SectorLisp.WasmBridge.RepairedInitialization

#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_counts
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_memory
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_globals
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_tables
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_no_start_elements
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_data_sizes
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_data_offsets
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_import_types
