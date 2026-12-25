import SectorLispWasm.RepairedInternModule
import SectorLispWasm.ReadControl
import SectorLispWasm.ScanRefinement
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- One concrete runtime for all mutually recursive READ branches and their existing helpers.
Only actual closure/index data is supplied, never an execution or correctness premise. -/
structure ReadRuntime extends ScanRuntime where
  eqAddress : Nat
  internAddress : Nat
  objectAddress : Nat
  listAddress : Nat
  valueAddress : Nat
  allocAddress : Nat
  frontierTemplate : Global
  atomTemplate : Global
  heapLimitTemplate : Global
  atomLimit : Nat
  heapLimit : Nat
  builtins : List (Nat × List X86.Byte)
  builtinCount : builtins.length=12
  builtinExact : builtins=InitialBuiltins.records
  atomLimitFits : atomLimit < 4294967296
  heapLimitFits : heapLimit < 4294967296
  eqBinding : inst.funcs[27]? = some eqAddress
  eqClosure : funcs[eqAddress]? = some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EqTokenBody.body)
  internBinding : inst.funcs[28]? = some internAddress
  internClosure : funcs[internAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32,.i32] InternFallbackRepair.body)
  objectBinding : inst.funcs[29]? = some objectAddress
  objectClosure : funcs[objectAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [] ReadBody.objectBody)
  listBinding : inst.funcs[30]? = some listAddress
  listClosure : funcs[listAddress]? = some (.funcNative inst (.tf [] [.i32]) [.i32,.i32,.i32] ReadBody.listBody)
  valueBinding : inst.funcs[31]? = some valueAddress
  valueClosure : funcs[valueAddress]? = some (.funcNative inst (.tf [] [.i32]) [] ReadBody.valueBody)
  allocBinding : inst.funcs[12]? = some allocAddress
  allocClosure : funcs[allocAddress]? = some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body)
  frontierBinding : inst.globs[2]? = some 2
  atomBinding : inst.globs[6]? = some 6
  heapLimitBinding : inst.globs[5]? = some 5

/-- Common scanner/global state, including the atom frontier and both independent limits. -/
structure ReadRuntimeState (env : ReadRuntime) (count fuel finish : Nat) (steps cache pending scratch : I32)
    (s : StoreRecord) (m : Memory) : Prop extends
    ScanRuntimeState env.toScanRuntime count fuel steps cache pending scratch s m where
  frontierLookup : s.globals[2]? = some {env.frontierTemplate with val := .int32 (BitVec.ofNat 32 finish)}
  atomLookup : s.globals[6]? = some {env.atomTemplate with val := .int32 (BitVec.ofNat 32 env.atomLimit)}
  heapLimitLookup : s.globals[5]? = some {env.heapLimitTemplate with val := .int32 (BitVec.ofNat 32 env.heapLimit)}
  finishBound : finish≤32768

/-- The complete actual tick retains every reader-specific frontier/limit field. -/
theorem ReadRuntimeState.afterTick {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) :
    ReadRuntimeState env count (fuel-1) finish (steps+1) cache pending scratch
      (scanTickStore env.toScanRuntime s fuel steps) m := by
  have other (j : Nat) (fuelDifferent : 3≠j) (stepsDifferent : 4≠j) :
      (scanTickStore env.toScanRuntime s fuel steps).globals[j]?=s.globals[j]? := by
    unfold scanTickStore tickStore
    rw [global_write_other _ 4 j _ _ stepsDifferent,global_write_other _ 3 j _ _ fuelDifferent]
  refine ⟨state.toScanRuntimeState.afterTick positive,?_,?_,?_,state.finishBound⟩
  · rw [other 2 (by decide) (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide) (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide) (by decide)]; exact state.heapLimitLookup

/-- Shared concrete state supplies every original name-search/creation context field. -/
def ReadRuntimeState.internContext {env : ReadRuntime} {count fuel finish scratch : Nat} {steps cache pending : I32}
    {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending (BitVec.ofNat 32 scratch) s m)
    (memory : 65536≤lengthMem m) : InternContext s env.inst m scratch :=
  {eqAddress := env.eqAddress,hitAddress := env.hitAddress,
   scratchGlobal := {env.scratchTemplate with val := .int32 (BitVec.ofNat 32 scratch)},
   eqBinding := env.eqBinding,eqClosure := by rw [state.funcs]; exact env.eqClosure,
   hitBinding := env.hitBinding,hitClosure := by rw [state.funcs]; exact env.hitClosure,
   scratchBinding := env.scratchBinding,scratchLookup := state.scratchLookup,scratchValue := rfl,
   memoryBinding := env.memoryBinding,memoryLookup := state.memory,atomMemory := memory}

/-- A complete scanner result supplies the common state; its proved global frame retains reader limits/frontier. -/
theorem ReadRuntimeState.afterScan {env : ReadRuntime} {count fuel fuel' finish : Nat}
    {steps steps' cache cache' pending pending' scratch : I32} {s s' : StoreRecord} {m m' : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (result : ScanRuntimeState env.toScanRuntime count fuel' steps' cache' pending' scratch s' m')
    (frame : ScanStoreFrame s s') :
    ReadRuntimeState env count fuel' finish steps' cache' pending' scratch s' m' := by
  refine ⟨result,?_,?_,?_,state.finishBound⟩
  · rw [frame 2 (by decide) (by decide) (by decide) (by decide)]; exact state.frontierLookup
  · rw [frame 6 (by decide) (by decide) (by decide) (by decide)]; exact state.atomLookup
  · rw [frame 5 (by decide) (by decide) (by decide) (by decide)]; exact state.heapLimitLookup

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterTick
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.internContext

#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.afterScan
