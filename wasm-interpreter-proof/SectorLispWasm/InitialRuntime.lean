import SectorLispWasm.AllocatedProfile
import SectorLispWasm.EvalRuntime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.InitialRuntime
open Wasm
/-- Concrete closures and indices are DERIVED from actual allocation.
Builtin spelling data remains a parameter until its initial memory representation
is proved; it is not an assumption about future machine execution. -/
def runtime (builtins : List (Nat × List X86.Byte)) (count : builtins.length=12) : EvalRuntime := {
  inst:=ModuleInitialization.inst
  funcs:=ModuleInitialization.allocated.funcs
  writeAddress:=1
  eventAddress:=2
  hitAddress:=3
  emitByteAddress:=23
  emitCharacterAddress:=24
  writeBinding:=by rfl
  eventBinding:=by rfl
  hitBinding:=by rfl
  emitByteBinding:=by rfl
  emitCharacterBinding:=by rfl
  writeClosure:=by rfl
  eventClosure:=by rfl
  hitClosure:=by rfl
  emitByteClosure:=by rfl
  emitCharacterClosure:=by rfl
  readAddress:=0
  requireAddress:=5
  readKeyAddress:=25
  cacheAddress:=7
  readBinding:=by rfl
  requireBinding:=by rfl
  readKeyBinding:=by rfl
  cacheBinding:=by rfl
  readClosure:=by rfl
  requireClosure:=by rfl
  readKeyClosure:=by rfl
  tickAddress:=6
  ensureAddress:=7
  scanAddress:=26
  fuelTemplate:=⟨.mut,.int32 0⟩
  stepsTemplate:=⟨.mut,.int32 0⟩
  countTemplate:=⟨.mut,.int32 0⟩
  cacheTemplate:=⟨.mut,.int32 0⟩
  pendingTemplate:=⟨.mut,.int32 0⟩
  scratchTemplate:=⟨.mut,.int32 0⟩
  cacheIndex:=by rfl
  tickBinding:=by rfl
  tickClosure:=by rfl
  ensureBinding:=by rfl
  ensureClosure:=by rfl
  scanBinding:=by rfl
  scanClosure:=by rfl
  countBinding:=by rfl
  fuelBinding:=by rfl
  stepsBinding:=by rfl
  pendingBinding:=by rfl
  scratchBinding:=by rfl
  memoryBinding:=by rfl
  eqAddress:=27
  internAddress:=28
  objectAddress:=29
  listAddress:=30
  valueAddress:=31
  allocAddress:=12
  frontierTemplate:=⟨.mut,.int32 0⟩
  atomTemplate:=⟨.mut,.int32 0⟩
  heapLimitTemplate:=⟨.mut,.int32 0⟩
  atomLimit:=32768
  heapLimit:=1000000
  builtins:=builtins
  builtinCount:=count
  atomLimitFits:=by decide +kernel
  heapLimitFits:=by decide +kernel
  eqBinding:=by rfl
  eqClosure:=by rfl
  internBinding:=by rfl
  internClosure:=by rfl
  objectBinding:=by rfl
  objectClosure:=by rfl
  listBinding:=by rfl
  listClosure:=by rfl
  valueBinding:=by rfl
  valueClosure:=by rfl
  allocBinding:=by rfl
  allocClosure:=by rfl
  frontierBinding:=by rfl
  atomBinding:=by rfl
  heapLimitBinding:=by rfl
  evalAddress:=22
  evlisAddress:=17
  evalBinding:=by rfl
  evalClosure:=by rfl
  evlisBinding:=by rfl
  evlisClosure:=by rfl
}
/-- Actual runtime functions are exactly the allocated native/host closures. -/
theorem functions (builtins : List (Nat × List X86.Byte)) (count : builtins.length=12) :
    (runtime builtins count).funcs=ModuleInitialization.allocated.funcs := rfl
/-- Actual evaluator bindings are supplied by allocation, including all native code. -/
theorem evaluator_bindings (builtins : List (Nat × List X86.Byte)) (count : builtins.length=12) :
    (runtime builtins count).inst.funcs[22]?=some 22 ∧
    (runtime builtins count).funcs[22]?=some (.funcNative ModuleInitialization.inst
      (.tf [.i32,.i32] [.i32]) [.i32] EvalBody.eval) :=
  ⟨(runtime builtins count).evalBinding,(runtime builtins count).evalClosure⟩
end SectorLisp.WasmBridge.InitialRuntime
#print axioms SectorLisp.WasmBridge.InitialRuntime.functions
#print axioms SectorLisp.WasmBridge.InitialRuntime.evaluator_bindings

#print axioms SectorLisp.WasmBridge.InitialRuntime.runtime
