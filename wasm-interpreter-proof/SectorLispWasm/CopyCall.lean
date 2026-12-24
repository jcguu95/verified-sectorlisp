import SectorLispWasm.CopyAtom

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete counter and closure hypotheses for the original tick, without a callee-correctness premise. -/
structure CopyTickContext (s : StoreRecord) (inst : Instance) where
  tickAddress : Nat
  requireAddress : Nat
  fuelIndex : Nat
  stepsIndex : Nat
  fuelGlobal : Global
  stepsGlobal : Global
  fuel : I32
  steps : I32
  tickBinding : inst.funcs[6]? = some tickAddress
  tickClosure : s.funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  requireBinding : inst.funcs[5]? = some requireAddress
  requireClosure : s.funcs[requireAddress]? = some
    (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  fuelBinding : inst.globs[3]? = some fuelIndex
  stepsBinding : inst.globs[4]? = some stepsIndex
  fuelLookup : s.globals[fuelIndex]? = some fuelGlobal
  stepsLookup : s.globals[stepsIndex]? = some stepsGlobal
  fuelValue : fuelGlobal.val = .int32 fuel
  stepsValue : stepsGlobal.val = .int32 steps
  distinct : fuelIndex ≠ stepsIndex
  nonzero : fuel ≠ 0

/-- Complete native copy invocation for atoms: actual entry, tick, hit and early caller return. -/
theorem copy_atom_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (w : HostWorld) (mark base p : I32) (address hitAddress : Nat)
    (h : CopyTickContext s inst) (atom : p.toNat < 32768)
    (binding : caller.inst.funcs[15]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body))
    (hitBinding : inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 mark,const32 base,const32 p,.basic (.call 15)],w⟩
      ⟨tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,
        caller,[const32 p],{w with rules := if (22 : I32) ∈ w.rules then w.rules else 22::w.rules}⟩ := by
  let args : List Wasm.Value := [.int32 mark,.int32 base,.int32 p]
  let locals : List ValueType := [.i32,.i32,.i32,.i32,.i32]
  let entry : Frame := {locs := args ++ nZeros locals,inst := inst}
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let rest := toEList (CopyBody.indexCode ++ CopyBody.oldCheck ++ CopyBody.recurseCode)
  have callStep : ReduceTuple (s,caller,[const32 mark,const32 base,const32 p,.basic (.call 15)])
      (s,caller,[const32 mark,const32 base,const32 p,.invoke address]) := by
    simpa only [ReduceTuple,const32,List.append_nil,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call binding) [const32 mark,const32 base,const32 p] []
        (by simp [constList,isConst,const32])
  have invoke : ReduceTuple (s,caller,[const32 mark,const32 base,const32 p,.invoke address])
      (s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]]) := by
    exact Reduce.invokeNative (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) locals CopyBody.body)
      [.i32,.i32,.i32] locals args args.length locals.length (nZeros locals) inst
      closure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have tick := tick_call_execution s entry inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
    h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure
    h.fuelBinding h.stepsBinding h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue
    h.distinct h.nonzero h.requireBinding h.requireClosure
  have tickRest := reduceTrans_append tick (toEList CopyBody.atomCheck ++ rest)
  have tickWrapped := reduceTrans_native_context tickRest caller 1
  have shape : toEList CopyBody.body = [.basic (.call 6)] ++ toEList CopyBody.atomCheck ++ rest := by
    simp only [CopyBody.body,rest,toEList,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  have tickWrapped' : ReduceTrans
      (s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]])
      (s1,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.atomCheck ++ rest)]]) := by
    simpa only [shape,List.append_assoc,List.nil_append] using tickWrapped
  obtain ⟨tickActs,tickRun,_⟩ := browser_run_of_reduceTrans tickWrapped' b w
  have saved : entry.locs[2]? = some (.int32 p) := by
    simp [entry,args]
  obtain ⟨atomActs,atomRun⟩ := copy_atom_after_tick b s1 caller entry w p hitAddress rest
    saved atom hitBinding (by simpa only [s1,tickStore,writeGlobal] using hitClosure)
  have enter : BrowserRun b [.internal,.internal]
      ⟨s,caller,[const32 mark,const32 base,const32 p,.basic (.call 15)],w⟩
      ⟨s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]],w⟩ :=
    .tail (.tail (.refl _) (.internal callStep)) (.internal invoke)
  exact ⟨_,browser_run_trans (browser_run_trans enter tickRun) atomRun⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_atom_call
