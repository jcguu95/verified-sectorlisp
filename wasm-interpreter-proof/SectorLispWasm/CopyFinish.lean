import SectorLispWasm.CopyRecursion

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copyAfterCallsFrame (f : Frame) (rp rq : Ptr) : Frame :=
  setLocalFrame (setLocalFrame f 5 (.int32 (runtimeWord rp))) 6 (.int32 (runtimeWord rq))

/-- Inductive call paths compose with the fully-proved actual allocation/return suffix.
The two call paths and the post-call resource/heap representation remain explicit induction duties. -/
theorem copy_recursive_suffix (b : HostBindings) (s s1 s2 : StoreRecord) (f : Frame)
    (w w1 w2 : HostWorld) (carActs cdrActs : List BrowserAction) (mark base next address : Nat)
    (p q rp rq : Ptr) (m : Memory) (heap : Heap) (h : AllocContext s2 f.inst m next)
    (stored : HeapStored heap next (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (limit : f.locs[1]? = some (.int32 (BitVec.ofNat 32 base)))
    (head : f.locs[5]? = some (.int32 (runtimeWord p)))
    (tail : f.locs[6]? = some (.int32 (runtimeWord q))) (locals : 7 < f.locs.length)
    (carCall : BrowserRun b carActs
      ⟨s,f,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord p),.basic (.call 15)],w⟩
      ⟨s1,f,[const32 (runtimeWord rp)],w1⟩)
    (cdrCall : BrowserRun b cdrActs
      ⟨s1,setLocalFrame f 5 (.int32 (runtimeWord rp)),
        [const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord q),.basic (.call 15)],w1⟩
      ⟨s2,setLocalFrame f 5 (.int32 (runtimeWord rp)),[const32 (runtimeWord rq)],w2⟩)
    (binding : f.inst.funcs[12]? = some address)
    (closure : s2.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (baseFits : base < 4294967296) (order : base ≤ next) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList (CopyBody.recurseCode.drop 20),w⟩
      ⟨fullAllocStore s2 m next h rp rq,
        setLocalFrame (copyAfterCallsFrame f rp rq) 7 (.int32 (BitVec.ofNat 32 next)),
        [const32 (runtimeWord (.cell (mark+(next-base))))],w2⟩ ∧
      HeapStored (fun a => if a = next then some (rp,rq) else heap a) (next+1)
        (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next rp rq).data) := by
  let f2 := copyAfterCallsFrame f rp rq
  obtain ⟨callActs,calls⟩ := copy_recursive_calls_compose b s s1 s2 f w w1 w2 carActs cdrActs
    (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base) (runtimeWord p) (runtimeWord q)
    (runtimeWord rp) (runtimeWord rq) marker limit head tail (by omega) carCall cdrCall
  have marker2 : f2.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) := by
    simpa [f2,copyAfterCallsFrame,setLocalFrame] using marker
  have limit2 : f2.locs[1]? = some (.int32 (BitVec.ofNat 32 base)) := by
    simpa [f2,copyAfterCallsFrame,setLocalFrame] using limit
  have localCount : 7 < f2.locs.length := by simpa [f2,copyAfterCallsFrame,setLocalFrame] using locals
  have head2 : f2.locs[5]? = some (.int32 (runtimeWord rp)) := by
    dsimp only [f2]
    rw [copyAfterCallsFrame,setLocalFrame_other _ 6 5 _ (by decide)]
    simpa only [setLocalFrame] using List.getElem?_set_self (by omega : 5 < f.locs.length)
  have tail2 : f2.locs[6]? = some (.int32 (runtimeWord rq)) := by
    unfold f2 copyAfterCallsFrame
    simpa only [setLocalFrame] using List.getElem?_set_self
      (show 6 < (setLocalFrame f 5 (.int32 (runtimeWord rp))).locs.length by simpa [setLocalFrame] using (show 6 < f.locs.length by omega))
  obtain ⟨suffix,represented⟩ := copy_allocation_suffix_execution s2 f2 m heap mark base next address
    rp rq h stored marker2 limit2 head2 tail2 localCount binding closure baseFits order
  obtain ⟨suffixActs,suffixRun,_⟩ := browser_run_of_reduceTrans suffix b w2
  have callsRest := browser_run_append calls copyAllocationSuffix
  have callsRest' : BrowserRun b callActs ⟨s,f,toEList (CopyBody.recurseCode.drop 20),w⟩
      ⟨s2,f2,copyAllocationSuffix,w2⟩ := by
    rw [copy_recursive_calls_exact.2]
    simpa only [appendBrowserConfig,f2,copyAfterCallsFrame,List.nil_append] using callsRest
  exact ⟨_,browser_run_trans callsRest' suffixRun,represented⟩

/-- A completed mixed body returns through the actual function label/local frame. -/
theorem browser_native_return (b : HostBindings) (s s' : StoreRecord) (caller f f' : Frame)
    (w w' : HostWorld) (acts : List BrowserAction) (code : List AdministrativeInstruction) (result : I32)
    (run : BrowserRun b acts ⟨s,f,code,w⟩ ⟨s',f',[const32 result],w'⟩) :
    BrowserRun b (acts ++ [.internal,.internal])
      ⟨s,caller,[.local 1 f [.label 1 [] code]],w⟩ ⟨s',caller,[const32 result],w'⟩ := by
  have nested := browser_run_native (browser_run_label run 1 []) caller 1
  have nested' : BrowserRun b acts ⟨s,caller,[.local 1 f [.label 1 [] code]],w⟩
      ⟨s',caller,[.local 1 f' [.label 1 [] [const32 result]]],w'⟩ := nested
  have leaveLabel : ReduceTuple (s',caller,[.local 1 f' [.label 1 [] [const32 result]]])
      (s',caller,[.local 1 f' [const32 result]]) :=
    Reduce.local (.simple (.labelConst (by simp [constList,isConst,const32])))
  have leaveLocal : ReduceTuple (s',caller,[.local 1 f' [const32 result]])
      (s',caller,[const32 result]) :=
    .simple (.localConst (by simp [constList,isConst,const32]) rfl)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    BrowserRun.tail (BrowserRun.tail nested' (.internal leaveLabel)) (.internal leaveLocal)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_recursive_suffix
#print axioms SectorLisp.WasmBridge.browser_native_return
