import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadInternState
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

def readObjectFrame (env : ReadRuntime) (length : I32) : Frame := {inst := env.inst,locs := [.int32 length]}
def readListFrame (env : ReadRuntime) : Frame := {inst := env.inst,locs := [.int32 0,.int32 0,.int32 0]}

/-- Actual native invocation and original tick, leaving its concrete body continuation. -/
theorem read_native_tick_entry {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (caller : Frame) (instanceEq : caller.inst=env.inst)
    (index address : Nat) (params locals : List ValueType) (args : List Wasm.Value) (rest : Wasm.Expr)
    (binding : env.inst.funcs[index]? = some address)
    (closure : env.funcs[address]? = some (.funcNative env.inst (.tf params [.i32]) locals ([.call 6]++rest)))
    (arguments : args.length=params.length) :
    ReduceTrans (s,caller,vToEList args++[.basic (.call index)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 {inst := env.inst,locs := args++nZeros locals} [.label 1 [] (toEList rest)]]) := by
  let entry : Frame := {inst := env.inst,locs := args++nZeros locals}
  have call : ReduceTuple (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,vToEList args++[.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call (s := s) (f := caller) (by rw [instanceEq]; exact binding)) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args++[.invoke address])
      (s,caller,[.local 1 entry [.label 1 [] (toEList ([.call 6]++rest))]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf params [.i32]) locals ([.call 6]++rest))
      params locals args args.length locals.length (nZeros locals) env.inst
      (by rw [state.funcs]; exact closure) rfl rfl rfl rfl arguments.symm rfl rfl rfl rfl
  let h := state.toScanRuntimeState.tickContext positive
  have tick := tick_call_execution s entry env.inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
    h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure h.fuelBinding h.stepsBinding
    h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue h.distinct h.nonzero h.requireBinding h.requireClosure
  have body : ReduceTrans (s,entry,toEList ([.call 6]++rest))
      (scanTickStore env.toScanRuntime s fuel steps,entry,toEList rest) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.map_cons,List.map_nil,List.nil_append,
      scanTickStore,h,ScanRuntimeState.tickContext] using reduceTrans_append tick (toEList rest)
  have entered : ReduceTrans (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList ([.call 6]++rest))]]) := .tail (.tail .refl call) invoke
  exact entered.trans (reduceTrans_native_context body caller 1)

/-- Complete actual object29 entry derives its one-local frame and shared tick transition. -/
theorem ReadRuntimeState.objectEntry {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (caller : Frame) (instanceEq : caller.inst=env.inst) (length : I32) :
    ReduceTrans (s,caller,[const32 length,.basic (.call 29)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (readObjectFrame env length) [.label 1 [] (toEList (ReadBody.objectCheck++ReadBody.objectAtom))]]) ∧
    ReadRuntimeState env count (fuel-1) finish (steps+1) cache pending scratch (scanTickStore env.toScanRuntime s fuel steps) m := by
  refine ⟨?_,state.afterTick positive⟩
  simpa only [vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,readObjectFrame,nZeros,const32] using
    read_native_tick_entry state positive caller instanceEq 29 env.objectAddress [.i32] [] [.int32 length]
      (ReadBody.objectCheck++ReadBody.objectAtom) env.objectBinding env.objectClosure rfl

/-- Complete actual list30 entry derives its three zero locals and shared tick transition. -/
theorem ReadRuntimeState.listEntry {env : ReadRuntime} {count fuel finish : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (caller : Frame) (instanceEq : caller.inst=env.inst) :
    ReduceTrans (s,caller,[.basic (.call 30)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (readListFrame env) [.label 1 [] (toEList (ReadBody.listScan++ReadBody.listCheck++ReadBody.listCons))]]) ∧
    ReadRuntimeState env count (fuel-1) finish (steps+1) cache pending scratch (scanTickStore env.toScanRuntime s fuel steps) m := by
  refine ⟨?_,state.afterTick positive⟩
  simpa only [vToEList,List.map_nil,List.nil_append,readListFrame,nZeros,List.map_cons,bitzero,Int.zero,BitVec.ofNat_eq_ofNat] using
    read_native_tick_entry state positive caller instanceEq 30 env.listAddress [] [.i32,.i32,.i32] []
      (ReadBody.listScan++ReadBody.listCheck++ReadBody.listCons) env.listBinding env.listClosure rfl

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_native_tick_entry
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.objectEntry
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadRuntimeState.listEntry
