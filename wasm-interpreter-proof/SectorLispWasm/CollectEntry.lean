import SectorLispWasm.CollectParts

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Compositional entry helper: the complete collector theorem supplies its actual copier path. -/
theorem collect_entry_execution (b : HostBindings) (s s' : StoreRecord) (f : Frame)
    (w w' : HostWorld) (mark base next : Nat) (p : Ptr) (root : I32)
    (g g' : Global) (copyActs : List BrowserAction)
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (input : f.locs[1]? = some (.int32 (runtimeWord p))) (locals : 4 < f.locs.length)
    (binding : f.inst.globs[1]? = some 1) (found : s.globals[1]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 base))
    (found' : s'.globals[1]? = some g') (value' : g'.val = .int32 (BitVec.ofNat 32 next))
    (fits : base < 4294967296) (order : base ≤ next)
    (copier : BrowserRun b copyActs
      ⟨s,collectBaseFrame f base,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord p),.basic (.call 15)],w⟩
      ⟨s',collectBaseFrame f base,[const32 root],w'⟩) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList CollectBody.entryCode,w⟩
      ⟨s',collectResultFrame (collectBaseFrame f base) root (next-base),[],w'⟩ := by
  let f1 := collectBaseFrame f base
  have marker1 : f1.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) :=
    (setLocalFrame_other f 2 0 _ (by decide)).trans marker
  have input1 : f1.locs[1]? = some (.int32 (runtimeWord p)) :=
    (setLocalFrame_other f 2 1 _ (by decide)).trans input
  have base1 : f1.locs[2]? = some (.int32 (BitVec.ofNat 32 base)) :=
    List.getElem?_set_self (by omega)
  let rest := [.basic (.call 15)] ++ toEList collectAfterCopy
  have save := collect_save_base s f base g binding found value (by omega)
  have args := collect_arguments s f1 mark base p marker1 base1 input1
  have entryPath : ReduceTrans (s,f,toEList CollectBody.entryCode)
      (s,f1,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord p)] ++ rest) := by
    have saved := reduceTrans_append save (toEList collectArgs ++ rest)
    have read := reduceTrans_append args rest
    have saved' : ReduceTrans (s,f,toEList CollectBody.entryCode) (s,f1,toEList collectArgs ++ rest) := by
      simpa only [collect_entry_shape,toEList,List.map_append,List.map_cons,List.map_nil,
        rest,List.append_assoc,List.nil_append] using saved
    exact saved'.trans read
  obtain ⟨prefixActs,prefixRun,_⟩ := browser_run_of_reduceTrans entryPath b w
  have called := browser_run_append copier (toEList collectAfterCopy)
  have called' : BrowserRun b copyActs
      ⟨s,f1,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),const32 (runtimeWord p)] ++ rest,w⟩
      ⟨s',f1,[const32 root] ++ toEList collectAfterCopy,w'⟩ := by
    simpa only [appendBrowserConfig,rest,List.cons_append,List.nil_append,List.append_assoc] using called
  have finish := collect_finish_copy s' f1 base next root g' binding found' value' base1
    (by simpa [f1,collectBaseFrame,setLocalFrame] using locals) fits order
  obtain ⟨finishActs,finishRun,_⟩ := browser_run_of_reduceTrans finish b w'
  exact ⟨_,browser_run_trans (browser_run_trans prefixRun called') finishRun⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.collect_entry_execution
