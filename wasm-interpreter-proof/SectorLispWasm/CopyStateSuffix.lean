import SectorLispWasm.CopyStateEntry

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Compose actual child paths with the actual allocation suffix and preserve the invariant.
This helper's child paths are discharged by the source induction, not assumed in its final theorem. -/
theorem CopyRuntimeState.recursiveSuffix {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s2 : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s2 m)
    (positive : 0 < fuel) (room : next < env.limit)
    (b : HostBindings) (s s1 : StoreRecord) (locs : List Wasm.Value)
    (w w1 w2 : HostWorld) (carActs cdrActs : List BrowserAction) (p q rp rq : Ptr)
    (marker : locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (limit : locs[1]? = some (.int32 (BitVec.ofNat 32 base)))
    (head : locs[5]? = some (.int32 (runtimeWord p)))
    (tail : locs[6]? = some (.int32 (runtimeWord q))) (locals : 7 < locs.length)
    (carCall : BrowserRun b carActs
      ⟨s,⟨locs,env.inst⟩,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord p),.basic (.call 15)],w⟩
      ⟨s1,⟨locs,env.inst⟩,[const32 (runtimeWord (mapPtr (C.renumber mark base) rp))],w1⟩)
    (cdrCall : BrowserRun b cdrActs
      ⟨s1,setLocalFrame ⟨locs,env.inst⟩ 5 (.int32 (runtimeWord (mapPtr (C.renumber mark base) rp))),
        [const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
          const32 (runtimeWord q),.basic (.call 15)],w1⟩
      ⟨s2,setLocalFrame ⟨locs,env.inst⟩ 5 (.int32 (runtimeWord (mapPtr (C.renumber mark base) rp))),
        [const32 (runtimeWord (mapPtr (C.renumber mark base) rq))],w2⟩) :
    let ctx := state.allocContext positive room
    let pr := mapPtr (C.renumber mark base) rp
    let qr := mapPtr (C.renumber mark base) rq
    (∃ acts, BrowserRun b acts
      ⟨s,⟨locs,env.inst⟩,toEList (CopyBody.recurseCode.drop 20),w⟩
      ⟨fullAllocStore s2 m next ctx pr qr,
        setLocalFrame (copyAfterCallsFrame ⟨locs,env.inst⟩ pr qr) 7 (.int32 (BitVec.ofNat 32 next)),
        [const32 (runtimeWord (mapPtr (C.renumber mark base) (.cell next)))],w2⟩) ∧
    CopyRuntimeState env src (write heap next (rp,rq)) mark base (next+1) (fuel-1) (steps+1)
      (fullAllocStore s2 m next ctx pr qr)
      (cellMemory (ensuredMemory m (allocEnd next)) next pr qr) := by
  let f : Frame := ⟨locs,env.inst⟩
  have frameLocals : 7 < f.locs.length := locals
  let pr := mapPtr (C.renumber mark base) rp
  let qr := mapPtr (C.renumber mark base) rq
  let ctx := state.allocContext positive room
  let f2 := copyAfterCallsFrame f pr qr
  obtain ⟨callActs,calls⟩ := copy_recursive_calls_compose b s s1 s2 f w w1 w2 carActs cdrActs
    (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base) (runtimeWord p) (runtimeWord q)
    (runtimeWord pr) (runtimeWord qr) marker limit head tail (by omega) carCall cdrCall
  have marker2 : f2.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) := by
    simpa [f2,copyAfterCallsFrame,setLocalFrame] using marker
  have limit2 : f2.locs[1]? = some (.int32 (BitVec.ofNat 32 base)) := by
    simpa [f2,copyAfterCallsFrame,setLocalFrame] using limit
  have localCount : 7 < f2.locs.length := by simpa [f2,copyAfterCallsFrame,setLocalFrame] using locals
  have head2 : f2.locs[5]? = some (.int32 (runtimeWord pr)) := by
    dsimp only [f2]
    rw [copyAfterCallsFrame,setLocalFrame_other _ 6 5 _ (by decide)]
    simpa only [setLocalFrame] using List.getElem?_set_self (by omega : 5 < f.locs.length)
  have tail2 : f2.locs[6]? = some (.int32 (runtimeWord qr)) := by
    unfold f2 copyAfterCallsFrame
    simpa only [setLocalFrame] using List.getElem?_set_self
      (show 6 < (setLocalFrame f 5 (.int32 (runtimeWord pr))).locs.length by simpa [setLocalFrame] using (show 6 < f.locs.length by omega))
  have baseFits : base < 4294967296 := by
    have lower := state.lower
    have bound := state.nextBound
    have fits := env.limitFits
    omega
  obtain ⟨suffix,_⟩ := staging_copy_suffix s2 f2 m src heap mark base next env.allocAddress rp rq
    ctx state.stored marker2 limit2 head2 tail2 localCount env.allocBinding
    (by rw [state.funcs]; exact env.allocClosure) baseFits state.order state.lower
  obtain ⟨suffixActs,suffixRun,_⟩ := browser_run_of_reduceTrans suffix b w2
  have callsRest := browser_run_append calls copyAllocationSuffix
  have callsRest' : BrowserRun b callActs ⟨s,f,toEList (CopyBody.recurseCode.drop 20),w⟩
      ⟨s2,f2,copyAllocationSuffix,w2⟩ := by
    rw [copy_recursive_calls_exact.2]
    simpa only [appendBrowserConfig,f2,copyAfterCallsFrame,List.nil_append] using callsRest
  exact ⟨⟨_,browser_run_trans callsRest' suffixRun⟩,state.afterAlloc positive room rp rq⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.recursiveSuffix
