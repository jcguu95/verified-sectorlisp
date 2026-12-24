import SectorLispWasm.ScanAppendRefinement
import SectorLispWasm.CopyCall

namespace SectorLisp.WasmBridge
open Wasm

def scanEntry : Wasm.Expr := [.call 6,.getGlobal 8,.setLocal 1]
def scanAfterEntry : Wasm.Expr := ScanBody.appendCheck ++ [.call 25,.setLocal 2,.getLocal 2,.setGlobal 8] ++
  ScanBody.spaceCheck ++ ScanBody.continueCheck ++ ScanBody.finish

theorem scan_entry_parts : ScanBody.body = scanEntry ++ scanAfterEntry := rfl

/-- Exact machine tick and saved old-pending local, before any scratch or input action. -/
theorem scan_entry_execution (s : StoreRecord) (f : Frame) (pending : I32)
    (h : CopyTickContext s f.inst) (pendingAddress : Nat) (pendingGlobal : Global)
    (pendingBinding : f.inst.globs[8]? = some pendingAddress)
    (pendingLookup : s.globals[pendingAddress]? = some pendingGlobal)
    (pendingValue : pendingGlobal.val = .int32 pending)
    (fuelDistinct : h.fuelIndex ≠ pendingAddress) (stepsDistinct : h.stepsIndex ≠ pendingAddress)
    (locals : 1 < f.locs.length) :
    ReduceTrans (s,f,toEList scanEntry)
      (tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,
        setLocalFrame f 1 (.int32 pending),[]) := by
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  have tick := tick_call_execution s f f.inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
    h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure h.fuelBinding h.stepsBinding
    h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue h.distinct h.nonzero h.requireBinding h.requireClosure
  have pending1 : s1.globals[pendingAddress]? = some pendingGlobal := by
    dsimp only [s1,tickStore]
    rw [global_write_other _ h.stepsIndex pendingAddress h.stepsGlobal (.int32 (h.steps+1)) stepsDistinct,
      global_write_other _ h.fuelIndex pendingAddress h.fuelGlobal (.int32 (h.fuel-1)) fuelDistinct]
    exact pendingLookup
  have read : ReduceTuple (s1,f,toEList [.getGlobal 8,.setLocal 1])
      (s1,f,[const32 pending,.basic (.setLocal 1)]) := by
    simpa only [ReduceTuple,toEList,List.map_cons,List.map_nil,pendingValue,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s1 f 8 pendingAddress pendingGlobal pendingBinding pending1) [.basic (.setLocal 1)]
  have save : ReduceTuple (s1,f,[const32 pending,.basic (.setLocal 1)])
      (s1,setLocalFrame f 1 (.int32 pending),[]) := Reduce.setLocal rfl locals rfl
  have saveRun : ReduceTrans (s1,f,toEList [.getGlobal 8,.setLocal 1])
      (s1,setLocalFrame f 1 (.int32 pending),[]) := .tail (.tail .refl read) save
  have start := reduceTrans_append tick (toEList [.getGlobal 8,.setLocal 1])
  simpa only [ReduceTrans,ReduceTuple,scanEntry,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,s1] using start.trans saveRun

/-- Real native scan26 invocation and prefix inside its original1parameter/2zero-local frame. -/
theorem scan_native_entry (s : StoreRecord) (caller : Frame) (inst : Instance) (length pending : I32)
    (h : CopyTickContext s inst) (scanAddress pendingAddress : Nat) (pendingGlobal : Global)
    (scanBinding : caller.inst.funcs[26]? = some scanAddress)
    (scanClosure : s.funcs[scanAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32] ScanBody.body))
    (pendingBinding : inst.globs[8]? = some pendingAddress)
    (pendingLookup : s.globals[pendingAddress]? = some pendingGlobal)
    (pendingValue : pendingGlobal.val = .int32 pending)
    (fuelDistinct : h.fuelIndex ≠ pendingAddress) (stepsDistinct : h.stepsIndex ≠ pendingAddress) :
    ReduceTrans (s,caller,[const32 length,.basic (.call 26)])
      (tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,caller,
        [.local 1 (setLocalFrame {inst := inst,locs := [.int32 length,.int32 0,.int32 0]} 1 (.int32 pending))
          [.label 1 [] (toEList scanAfterEntry)]]) := by
  let args : List Wasm.Value := [.int32 length]
  let entry : Frame := {inst := inst,locs := args ++ nZeros [.i32,.i32]}
  have call : ReduceTuple (s,caller,[const32 length,.basic (.call 26)])
      (s,caller,[const32 length,.invoke scanAddress]) :=
    reduce_context (Reduce.call scanBinding) [const32 length] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 length,.invoke scanAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList ScanBody.body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32] ScanBody.body)
      [.i32] [.i32,.i32] args 1 2 (nZeros [.i32,.i32]) inst scanClosure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have body := scan_entry_execution s entry pending h pendingAddress pendingGlobal pendingBinding pendingLookup
    pendingValue fuelDistinct stepsDistinct (by simp [entry,args,nZeros])
  have nested := reduceTrans_native_context (reduceTrans_append body (toEList scanAfterEntry)) caller 1
  have entered : ReduceTrans (s,caller,[const32 length,.basic (.call 26)])
      (s,caller,[.local 1 entry [.label 1 [] (toEList ScanBody.body)]]) := .tail (.tail .refl call) invoke
  have next : ReduceTrans (s,caller,[.local 1 entry [.label 1 [] (toEList ScanBody.body)]])
      (tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,caller,
        [.local 1 (setLocalFrame {inst := inst,locs := [.int32 length,.int32 0,.int32 0]} 1 (.int32 pending))
          [.label 1 [] (toEList scanAfterEntry)]]) := by
    simpa only [scan_entry_parts,toEList,List.map_append,List.nil_append,entry,args,nZeros,bitzero,Int.zero,BitVec.ofNat_eq_ofNat,
      List.map_cons,List.map_nil,List.cons_append] using nested
  exact entered.trans next

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_entry_parts
#print axioms SectorLisp.WasmBridge.scan_entry_execution
#print axioms SectorLisp.WasmBridge.scan_native_entry
