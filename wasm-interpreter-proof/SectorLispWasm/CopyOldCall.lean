import SectorLispWasm.CopyOld

namespace SectorLisp.WasmBridge
open Wasm

/-- Complete native copy invocation for old pointers: actual entry, tick, hit and early caller return. -/
theorem copy_old_call (b : HostBindings) (s : StoreRecord) (caller : Frame) (inst : Instance)
    (w : HostWorld) (mark base p : I32) (address hitAddress : Nat)
    (h : CopyTickContext s inst) (cell : 32768 ≤ p.toNat)
    (old : (copyIndex p).toNat < mark.toNat)
    (binding : caller.inst.funcs[15]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body))
    (hitBinding : inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 mark,const32 base,const32 p,.basic (.call 15)],w⟩
      ⟨tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,
        caller,[const32 p],{w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := by
  let args : List Wasm.Value := [.int32 mark,.int32 base,.int32 p]
  let locals : List ValueType := [.i32,.i32,.i32,.i32,.i32]
  let entry : Frame := {locs := args ++ nZeros locals,inst := inst}
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  let rest := toEList CopyBody.recurseCode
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
  have tickRest := reduceTrans_append tick (toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)
  have tickWrapped := reduceTrans_native_context tickRest caller 1
  have shape : toEList CopyBody.body = [.basic (.call 6)] ++ toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest := by
    simp only [CopyBody.body,rest,toEList,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  have tickWrapped' : ReduceTrans
      (s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]])
      (s1,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)]]) := by
    simpa only [shape,List.append_assoc,List.nil_append] using tickWrapped
  obtain ⟨tickActs,tickRun,_⟩ := browser_run_of_reduceTrans tickWrapped' b w
  have saved : entry.locs[2]? = some (.int32 p) := by
    simp [entry,args]
  have marker : entry.locs[0]? = some (.int32 mark) := by simp [entry,args]
  have localCount : 3 < entry.locs.length := by simp [entry,args,locals,nZeros]
  obtain ⟨oldActs,oldRun⟩ := copy_old_after_tick b s1 caller entry w p mark hitAddress rest
    saved marker localCount cell old hitBinding (by simpa only [s1,tickStore,writeGlobal] using hitClosure)
  have enter : BrowserRun b [.internal,.internal]
      ⟨s,caller,[const32 mark,const32 base,const32 p,.basic (.call 15)],w⟩
      ⟨s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]],w⟩ :=
    .tail (.tail (.refl _) (.internal callStep)) (.internal invoke)
  exact ⟨_,browser_run_trans (browser_run_trans enter tickRun) oldRun⟩


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_old_call
