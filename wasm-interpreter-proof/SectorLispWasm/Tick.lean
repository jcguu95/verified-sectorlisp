import SectorLispWasm.Guards
import SectorLispWasm.Globals

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete store result of a successful tick: fuel-- followed by steps++. -/
def tickStore (s : StoreRecord) (fuelIndex stepsIndex : Nat)
    (fuelGlobal stepsGlobal : Global) (fuel steps : I32) : StoreRecord :=
  writeGlobal (writeGlobal s fuelIndex fuelGlobal (.int32 (fuel-1)))
    stepsIndex stepsGlobal (.int32 (steps+1))

private def tickCheck : List AdministrativeInstruction :=
  [.basic (.getGlobal 3),const32 1,const32 0,.basic (.call 5)]

/-- Full tick body, including its concrete successful require invocation. -/
theorem tick_body_execution (s : StoreRecord) (f : Frame)
    (fuelIndex stepsIndex requireAddress : Nat) (fuelGlobal stepsGlobal : Global)
    (fuel steps : I32)
    (fuelBinding : f.inst.globs[3]? = some fuelIndex)
    (stepsBinding : f.inst.globs[4]? = some stepsIndex)
    (fuelLookup : s.globals[fuelIndex]? = some fuelGlobal)
    (stepsLookup : s.globals[stepsIndex]? = some stepsGlobal)
    (fuelValue : fuelGlobal.val = .int32 fuel) (stepsValue : stepsGlobal.val = .int32 steps)
    (distinct : fuelIndex ≠ stepsIndex) (nonzero : fuel ≠ 0)
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,f,toEList GuardBody.tickBody)
      (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps,f,[]) := by
  have read : ReduceTuple (s,f,tickCheck)
      (s,f,[const32 fuel,const32 1,const32 0,.basic (.call 5)]) := by
    simpa only [ReduceTuple, tickCheck, fuelValue, const32,
      List.cons_append, List.nil_append] using
      reduce_append (global_read_step s f 3 fuelIndex fuelGlobal fuelBinding fuelLookup)
        [const32 1,const32 0,.basic (.call 5)]
  have readTrans : ReduceTrans (s,f,tickCheck)
      (s,f,[const32 fuel,const32 1,const32 0,.basic (.call 5)]) := .tail .refl read
  have check : ReduceTrans (s,f,tickCheck) (s,f,[]) :=
    readTrans.trans
      (require_call_execution s f f.inst requireAddress fuel 1 0 requireBinding requireClosure nonzero)
  let s1 := writeGlobal s fuelIndex fuelGlobal (.int32 (fuel-1))
  have decrement : ReduceTrans (s,f,globalModify 3 .sub 1) (s1,f,[]) :=
    global_modify_execution s f 3 fuelIndex fuelGlobal fuel 1 (fuel-1) .sub
      fuelBinding fuelLookup fuelValue rfl
  have stepsLookup1 : s1.globals[stepsIndex]? = some stepsGlobal := by
    dsimp only [s1]
    rw [global_write_other s fuelIndex stepsIndex fuelGlobal (.int32 (fuel-1)) distinct]
    exact stepsLookup
  have increment : ReduceTrans (s1,f,globalModify 4 .add 1)
      (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps,f,[]) :=
    global_modify_execution s1 f 4 stepsIndex stepsGlobal steps 1 (steps+1) .add
      stepsBinding stepsLookup1 stepsValue rfl
  have check' : ReduceTrans
      (s,f,tickCheck ++ globalModify 3 .sub 1 ++ globalModify 4 .add 1)
      (s,f,globalModify 3 .sub 1 ++ globalModify 4 .add 1) := by
    simpa only [List.append_assoc, List.nil_append] using
      reduceTrans_append check (globalModify 3 .sub 1 ++ globalModify 4 .add 1)
  have decrement' : ReduceTrans (s,f,globalModify 3 .sub 1 ++ globalModify 4 .add 1)
      (s1,f,globalModify 4 .add 1) := by
    simpa only [List.nil_append] using reduceTrans_append decrement (globalModify 4 .add 1)
  have shape : toEList GuardBody.tickBody =
      tickCheck ++ globalModify 3 .sub 1 ++ globalModify 4 .add 1 := rfl
  rw [shape]
  exact (check'.trans decrement').trans increment

/-- Full tick invocation, with exact initial frame and caller return. -/
theorem tick_call_execution (s : StoreRecord) (caller : Frame) (inst : Instance)
    (tickAddress fuelIndex stepsIndex requireAddress : Nat) (fuelGlobal stepsGlobal : Global)
    (fuel steps : I32)
    (tickBinding : caller.inst.funcs[6]? = some tickAddress)
    (tickClosure : s.funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody))
    (fuelBinding : inst.globs[3]? = some fuelIndex) (stepsBinding : inst.globs[4]? = some stepsIndex)
    (fuelLookup : s.globals[fuelIndex]? = some fuelGlobal)
    (stepsLookup : s.globals[stepsIndex]? = some stepsGlobal)
    (fuelValue : fuelGlobal.val = .int32 fuel) (stepsValue : stepsGlobal.val = .int32 steps)
    (distinct : fuelIndex ≠ stepsIndex) (nonzero : fuel ≠ 0)
    (requireBinding : inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)) :
    ReduceTrans (s,caller,[.basic (.call 6)])
      (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps,caller,[]) := by
  let frame : Frame := {locs := [],inst := inst}
  have exec := tick_body_execution s frame fuelIndex stepsIndex requireAddress fuelGlobal stepsGlobal
    fuel steps fuelBinding stepsBinding fuelLookup stepsLookup fuelValue stepsValue distinct nonzero
    requireBinding requireClosure
  simpa only [vToEList, List.map_nil, List.nil_append, nZeros] using
    call_native_execution s (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps)
      caller frame inst 6 tickAddress [] [] [] GuardBody.tickBody [] [] tickBinding tickClosure rfl rfl exec

/-- The completed tick has the exact counter values and preserves machine memory/function tables. -/
theorem tickStore_observations (s : StoreRecord) (fuelIndex stepsIndex : Nat)
    (fuelGlobal stepsGlobal : Global) (fuel steps : I32)
    (fuelLookup : s.globals[fuelIndex]? = some fuelGlobal)
    (stepsLookup : s.globals[stepsIndex]? = some stepsGlobal) (distinct : fuelIndex ≠ stepsIndex) :
    (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps).globals[fuelIndex]? =
      some {fuelGlobal with val := .int32 (fuel-1)} ∧
    (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps).globals[stepsIndex]? =
      some {stepsGlobal with val := .int32 (steps+1)} ∧
    (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps).mems = s.mems ∧
    (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps).funcs = s.funcs ∧
    (tickStore s fuelIndex stepsIndex fuelGlobal stepsGlobal fuel steps).tables = s.tables := by
  let s1 := writeGlobal s fuelIndex fuelGlobal (.int32 (fuel-1))
  have stepsLookup1 : s1.globals[stepsIndex]? = some stepsGlobal := by
    dsimp only [s1]
    rw [global_write_other s fuelIndex stepsIndex fuelGlobal (.int32 (fuel-1)) distinct]
    exact stepsLookup
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · dsimp only [tickStore]
    rw [global_write_other _ stepsIndex fuelIndex stepsGlobal (.int32 (steps+1)) (Ne.symm distinct)]
    exact global_write_lookup s fuelIndex fuelGlobal (.int32 (fuel-1)) fuelLookup
  · exact global_write_lookup s1 stepsIndex stepsGlobal (.int32 (steps+1)) stepsLookup1

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.tick_body_execution
#print axioms SectorLisp.WasmBridge.tick_call_execution

#print axioms SectorLisp.WasmBridge.tickStore_observations
