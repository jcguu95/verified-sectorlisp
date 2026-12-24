import SectorLispWasm.ScanTerminalRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Composition helper for a recursive induction hypothesis: the actual hit, local read,
recursive call26, and early return through both labels. The child run remains an explicit
induction duty here; this helper alone is not recursive scanner correctness. -/
theorem scan_repeat_block (b : HostBindings) (s s' : StoreRecord) (caller f : Frame)
    (w w' : HostWorld) (length result rule : I32) (hitAddress : Nat)
    (rest : List AdministrativeInstruction) (childActs : List BrowserAction)
    (saved : f.locs[0]?=some (.int32 length))
    (binding : f.inst.funcs[3]?=some hitAddress)
    (closure : s.funcs[hitAddress]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (child : BrowserRun b childActs ⟨s,f,[const32 length,.basic (.call 26)],hitWorld w rule⟩
      ⟨s',f,[const32 result],w'⟩) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) (ScanBody.repeatBranch rule))]++rest)]],w⟩
      ⟨s',caller,[const32 result],w'⟩ := by
  obtain ⟨hitActs,hit⟩:=browser_hit_call b s f w hitAddress rule binding closure
  have savedRead : ReduceTuple (s,f,[.basic (.getLocal 0),.basic (.call 26),.basic .return_])
      (s,f,[const32 length,.basic (.call 26),.basic .return_]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call 26),.basic .return_]
  have hitPath := BrowserRun.tail (browser_run_append hit
    [.basic (.getLocal 0),.basic (.call 26),.basic .return_]) (.internal savedRead)
  have body := browser_run_trans hitPath (browser_run_append child [.basic .return_])
  have body' : BrowserRun b (hitActs++[.internal]++childActs)
      ⟨s,f,toEList (ScanBody.repeatBranch rule),w⟩ ⟨s',f,[const32 result,.basic .return_],w'⟩ := by
    simpa only [ScanBody.repeatBranch,toEList,List.map_cons,List.map_nil,appendBrowserConfig,const32,
      List.cons_append,List.nil_append] using body
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) (ScanBody.repeatBranch rule))])
      (s,f,[.label 0 [] (toEList (ScanBody.repeatBranch rule))]) :=
    Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl
  have enterWrapped : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) (ScanBody.repeatBranch rule))]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList (ScanBody.repeatBranch rule))]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append enter rest) 1)
  have nested := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body' 0 []) rest) 1 []) caller 1
  have nested' : BrowserRun b (hitActs++[.internal]++childActs)
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList (ScanBody.repeatBranch rule))]++rest)]],w⟩
      ⟨s',caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 result,.basic .return_]]++rest)]],w'⟩ := nested
  have start : BrowserRun b [.internal]
      ⟨s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) (ScanBody.repeatBranch rule))]++rest)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList (ScanBody.repeatBranch rule))]++rest)]],w⟩ :=
    .tail (.refl _) (.internal enterWrapped)
  exact ⟨_,BrowserRun.tail (browser_run_trans start nested') (.internal (copy_atom_return s' caller f result rest))⟩

/-- The actual whitespace if chooses rule25 and returns the proved recursive child result. -/
theorem scan_space_repeat (env : ScanRuntime) (b : HostBindings) (s s' : StoreRecord) (caller f : Frame)
    (w w' : HostWorld) (length old result : I32) (childActs : List BrowserAction)
    (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (savedLength : f.locs[0]?=some (.int32 length)) (savedOld : f.locs[1]?=some (.int32 old))
    (space : old.toNat≤32)
    (child : BrowserRun b childActs ⟨s,f,[const32 length,.basic (.call 26)],hitWorld w 25⟩
      ⟨s',f,[const32 result],w'⟩) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList scanTerminalRest)]],w⟩
      ⟨s',caller,[const32 result],w'⟩ := by
  let rest := toEList (ScanBody.continueCheck++ScanBody.finish)
  have selected : ReduceTrans (s,f,toEList ScanBody.spaceCheck)
      (s,f,[.basic (.block (.result none) (ScanBody.repeatBranch 25))]) := by
    simpa only [space,ite_true] using scan_space_selection s f old savedOld
  have wrapped := reduceTrans_native_context (reduceTrans_append selected rest) caller 1
  obtain ⟨preActs,pre,_⟩:=browser_run_of_reduceTrans wrapped b w
  obtain ⟨bodyActs,body⟩:=scan_repeat_block b s s' caller f w w' length result 25 env.hitAddress rest childActs
    savedLength (by rw [instEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure) child
  refine ⟨preActs++bodyActs,?_⟩
  simpa only [scanTerminalRest,toEList,List.map_append,List.append_assoc,rest] using browser_run_trans pre body

/-- The actual long-token condition chooses rule26 after the whitespace empty branch. -/
theorem scan_long_repeat (env : ScanRuntime) (b : HostBindings) (s s' : StoreRecord) (caller f : Frame)
    (w w' : HostWorld) (length old key result : I32) (childActs : List BrowserAction)
    (instEq : f.inst=env.inst) (funcs : s.funcs=env.funcs)
    (savedLength : f.locs[0]?=some (.int32 length)) (savedOld : f.locs[1]?=some (.int32 old))
    (savedKey : f.locs[2]?=some (.int32 key)) (nonspace : 32<old.toNat) (more : scanContinue old key=true)
    (child : BrowserRun b childActs ⟨s,f,[const32 length,.basic (.call 26)],hitWorld w 26⟩
      ⟨s',f,[const32 result],w'⟩) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList scanTerminalRest)]],w⟩
      ⟨s',caller,[const32 result],w'⟩ := by
  have space : ReduceTrans (s,f,toEList ScanBody.spaceCheck) (s,f,[]) := by
    have selected : ReduceTrans (s,f,toEList ScanBody.spaceCheck)
        (s,f,[.basic (.block (.result none) [])]) := by
      simpa only [show ¬old.toNat≤32 by omega,ite_false] using scan_space_selection s f old savedOld
    exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))
  have selected : ReduceTrans (s,f,toEList ScanBody.continueCheck)
      (s,f,[.basic (.block (.result none) (ScanBody.repeatBranch 26))]) := by
    simpa only [more,ite_true] using scan_continue_selection s f old key savedOld savedKey
  have first := reduceTrans_append space (toEList (ScanBody.continueCheck++ScanBody.finish))
  have second := reduceTrans_append selected (toEList ScanBody.finish)
  have checks : ReduceTrans (s,f,toEList scanTerminalRest)
      (s,f,[.basic (.block (.result none) (ScanBody.repeatBranch 26))]++toEList ScanBody.finish) := by
    simpa only [ReduceTrans,ReduceTuple,scanTerminalRest,toEList,List.map_append,List.nil_append,List.append_assoc] using first.trans second
  obtain ⟨preActs,pre,_⟩:=browser_run_of_reduceTrans (reduceTrans_native_context checks caller 1) b w
  obtain ⟨bodyActs,body⟩:=scan_repeat_block b s s' caller f w w' length result 26 env.hitAddress
    (toEList ScanBody.finish) childActs savedLength
    (by rw [instEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure) child
  exact ⟨preActs++bodyActs,browser_run_trans pre body⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.scan_repeat_block
#print axioms SectorLisp.WasmBridge.scan_space_repeat
#print axioms SectorLisp.WasmBridge.scan_long_repeat
