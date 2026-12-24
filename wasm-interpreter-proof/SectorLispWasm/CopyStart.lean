import SectorLispWasm.CopyEntry

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copyCallFrame (inst : Instance) (mark base pointer : I32) : Frame :=
  {locs := [.int32 mark,.int32 base,.int32 pointer] ++ nZeros [.i32,.i32,.i32,.i32,.i32],inst := inst}

/-- Actual native copy invocation reaches the first recursive call with both source fields saved.
This is a prefix theorem; it does not assume or claim correctness of the pending recursive calls. -/
theorem copy_native_recursive_prefix (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (w : HostWorld) (m : Memory) (heap : Heap) (next index : Nat)
    (mark base : I32) (p q : Ptr) (address hitAddress : Nat) (h : CopyTickContext s inst)
    (encoded : 32768+4*index < 4294967296) (new : mark.toNat ≤ index) (room : index < base.toNat)
    (copyBinding : caller.inst.funcs[15]? = some address)
    (copyClosure : s.funcs[address]? = some
      (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body))
    (hitBinding : inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (memoryBinding : inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (stored : HeapStored heap next (memoryView m.data)) (allocated : index < next)
    (found : heap index = some (p,q)) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 mark,const32 base,const32 (runtimeWord (.cell index)),.basic (.call 15)],w⟩
      ⟨tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps,caller,
        [.local 1 (copyReadyFrame (copyCallFrame inst mark base (runtimeWord (.cell index))) index p q)
          [.label 1 [] (toEList (CopyBody.recurseCode.drop 20))]],
        {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
  let args : List Wasm.Value := [.int32 mark,.int32 base,.int32 (runtimeWord (.cell index))]
  let locals : List ValueType := [.i32,.i32,.i32,.i32,.i32]
  let entry := copyCallFrame inst mark base (runtimeWord (.cell index))
  let s1 := tickStore s h.fuelIndex h.stepsIndex h.fuelGlobal h.stepsGlobal h.fuel h.steps
  have callStep : ReduceTuple
      (s,caller,[const32 mark,const32 base,const32 (runtimeWord (.cell index)),.basic (.call 15)])
      (s,caller,[const32 mark,const32 base,const32 (runtimeWord (.cell index)),.invoke address]) := by
    simpa only [ReduceTuple,const32,List.append_nil,List.cons_append,List.nil_append] using
      reduce_context (Reduce.call copyBinding) [const32 mark,const32 base,const32 (runtimeWord (.cell index))] []
        (by simp [constList,isConst,const32])
  have invoke : ReduceTuple
      (s,caller,[const32 mark,const32 base,const32 (runtimeWord (.cell index)),.invoke address])
      (s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]]) := by
    exact Reduce.invokeNative (.funcNative inst (.tf [.i32,.i32,.i32] [.i32]) locals CopyBody.body)
      [.i32,.i32,.i32] locals args args.length locals.length (nZeros locals) inst
      copyClosure rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have tick := tick_call_execution s entry inst h.tickAddress h.fuelIndex h.stepsIndex h.requireAddress
    h.fuelGlobal h.stepsGlobal h.fuel h.steps h.tickBinding h.tickClosure
    h.fuelBinding h.stepsBinding h.fuelLookup h.stepsLookup h.fuelValue h.stepsValue
    h.distinct h.nonzero h.requireBinding h.requireClosure
  have tickRest := reduceTrans_append tick copyPostTick
  have tickWrapped := reduceTrans_native_context tickRest caller 1
  have tickWrapped' : ReduceTrans
      (s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]])
      (s1,caller,[.local 1 entry [.label 1 [] copyPostTick]]) := by
    simpa only [copy_post_tick_exact,List.nil_append] using tickWrapped
  obtain ⟨tickActs,tickRun,_⟩ := browser_run_of_reduceTrans tickWrapped' b w
  have saved : entry.locs[2]? = some (.int32 (runtimeWord (.cell index))) := by simp [entry,copyCallFrame]
  have marker : entry.locs[0]? = some (.int32 mark) := by simp [entry,copyCallFrame]
  have limit : entry.locs[1]? = some (.int32 base) := by simp [entry,copyCallFrame]
  have localCount : 6 < entry.locs.length := by simp [entry,copyCallFrame,nZeros]
  obtain ⟨fieldActs,fields⟩ := copy_recursive_after_tick b s1 caller entry w m heap next index mark base p q
    hitAddress h.requireAddress encoded saved marker limit new room localCount hitBinding
    (by simpa only [s1,tickStore,writeGlobal] using hitClosure) h.requireBinding
    (by simpa only [s1,tickStore,writeGlobal,entry,copyCallFrame] using h.requireClosure) memoryBinding
    (by simpa only [s1,tickStore,writeGlobal] using memory) stored allocated found fits capacity
  have enter : BrowserRun b [.internal,.internal]
      ⟨s,caller,[const32 mark,const32 base,const32 (runtimeWord (.cell index)),.basic (.call 15)],w⟩
      ⟨s,caller,[.local 1 entry [.label 1 [] (toEList CopyBody.body)]],w⟩ :=
    .tail (.tail (.refl _) (.internal callStep)) (.internal invoke)
  exact ⟨_,browser_run_trans (browser_run_trans enter tickRun) fields⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_native_recursive_prefix
