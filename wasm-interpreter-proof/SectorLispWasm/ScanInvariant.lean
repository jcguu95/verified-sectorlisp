import SectorLispWasm.ScanRuntime

namespace SectorLisp.WasmBridge
open Wasm

def scanFrame (env : ScanRuntime) (length : I32) : Frame :=
  {inst := env.inst,locs := [.int32 length,.int32 0,.int32 0]}
def scanPendingFrame (env : ScanRuntime) (length pending : I32) : Frame :=
  setLocalFrame (scanFrame env length) 1 (.int32 pending)
def scanAppendedFrame (env : ScanRuntime) (length pending : I32) : Frame :=
  setLocalFrame (scanPendingFrame env length pending) 0 (.int32 (length+1))

/-- All append execution hypotheses are derived from the common state and explicit memory bounds. -/
def ScanRuntimeState.appendContext {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (f : Frame) (instEq : f.inst=env.inst) (length : I32) (pages : Nat)
    (whole : lengthMem m=pages*pageSize) (memoryType : m.type.address=.i32) (pagesFit : pages<65536)
    (nowrap : scratch.toNat+length.toNat+1+65535<4294967296)
    (capacity : max pages (ceilingPages (scratch+length+1).toNat) ≤ m.type.address.pageLimit)
    (maximum : m.type.limits.max.all (max pages (ceilingPages (scratch+length+1).toNat) ≤ ·)=true) :
    ScanAppendContext s f m scratch length :=
  {scratchAddress := 9,scratchGlobal := {env.scratchTemplate with val := .int32 scratch},
   ensureAddress := env.ensureAddress,requireAddress := env.requireAddress,pages := pages,
   scratchBinding := by rw [instEq]; exact env.scratchBinding,
   scratchLookup := state.scratchLookup,scratchValue := rfl,
   memoryBinding := by rw [instEq]; exact env.memoryBinding,memoryLookup := state.memory,
   ensureBinding := by rw [instEq]; exact env.ensureBinding,
   ensureClosure := by rw [state.funcs,instEq]; exact env.ensureClosure,
   requireBinding := by rw [instEq]; exact env.requireBinding,
   requireClosure := by rw [state.funcs,instEq]; exact env.requireClosure,
   wholePages := whole,memoryType := memoryType,pagesFit := pagesFit,nowrap := nowrap,
   capacity := capacity,maximum := maximum}

/-- Actual native scan26 entry under one common state invariant, including the exact fuel transition. -/
theorem ScanRuntimeState.nativeEntry {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (positive : 0<fuel) (caller : Frame) (instEq : caller.inst=env.inst) (length : I32) :
    ReduceTrans (s,caller,[const32 length,.basic (.call 26)])
      (scanTickStore env s fuel steps,caller,
        [.local 1 (scanPendingFrame env length pending) [.label 1 [] (toEList scanAfterEntry)]]) ∧
    ScanRuntimeState env count (fuel-1) (steps+1) cache pending scratch (scanTickStore env s fuel steps) m := by
  refine ⟨?_,state.afterTick positive⟩
  have entry := scan_native_entry s caller env.inst length pending (state.tickContext positive)
    env.scanAddress 8 {env.pendingTemplate with val := .int32 pending}
    (by rw [instEq]; exact env.scanBinding) (by rw [state.funcs]; exact env.scanClosure)
    env.pendingBinding state.pendingLookup rfl (by change (3 : Nat) ≠ 8; decide) (by change (4 : Nat) ≠ 8; decide)
  exact entry

/-- The original three locals after entry and append; none is inferred from a hypothetical child run. -/
theorem scan_frame_locals (env : ScanRuntime) (length pending : I32) :
    (scanPendingFrame env length pending).locs[0]?=some (.int32 length) ∧
    (scanPendingFrame env length pending).locs[1]?=some (.int32 pending) ∧
    (scanAppendedFrame env length pending).locs[0]?=some (.int32 (length+1)) ∧
    (scanAppendedFrame env length pending).locs[1]?=some (.int32 pending) ∧
    (scanAppendedFrame env length pending).locs.length=3 ∧
    (scanAppendedFrame env length pending).inst=env.inst := by
  simp [scanPendingFrame,scanAppendedFrame,scanFrame,setLocalFrame]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.appendContext
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.nativeEntry
#print axioms SectorLisp.WasmBridge.scan_frame_locals
