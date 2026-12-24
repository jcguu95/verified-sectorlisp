import SectorLispWasm.CopyAllocate

namespace SectorLisp.WasmBridge
open Wasm

def recursiveCopyCall (j : Nat) : List AdministrativeInstruction :=
  [.basic (.getLocal 0),.basic (.getLocal 1),.basic (.getLocal j),.basic (.call 15),.basic (.setLocal j)]
def copyRecursiveCalls : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 20 |>.take 10)

theorem copy_recursive_calls_exact : copyRecursiveCalls = recursiveCopyCall 5 ++ recursiveCopyCall 6 ∧
    toEList (CopyBody.recurseCode.drop 20) = copyRecursiveCalls ++ copyAllocationSuffix := by decide +kernel

/-- Original argument reads for either recursive call; local6 remains the saved cdr until its turn. -/
theorem recursive_copy_arguments (s : StoreRecord) (f : Frame) (j : Nat) (mark base pointer : I32)
    (marker : f.locs[0]? = some (.int32 mark)) (limit : f.locs[1]? = some (.int32 base))
    (saved : f.locs[j]? = some (.int32 pointer)) :
    ReduceTrans (s,f,[.basic (.getLocal 0),.basic (.getLocal 1),.basic (.getLocal j)])
      (s,f,[const32 mark,const32 base,const32 pointer]) := by
  have h1 : ReduceTuple (s,f,[.basic (.getLocal 0),.basic (.getLocal 1),.basic (.getLocal j)])
      (s,f,[const32 mark,.basic (.getLocal 1),.basic (.getLocal j)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal marker) [.basic (.getLocal 1),.basic (.getLocal j)]
  have h2 : ReduceTuple (s,f,[const32 mark,.basic (.getLocal 1),.basic (.getLocal j)])
      (s,f,[const32 mark,const32 base,.basic (.getLocal j)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal limit) [const32 mark] [.basic (.getLocal j)] rfl
  have h3 : ReduceTuple (s,f,[const32 mark,const32 base,.basic (.getLocal j)])
      (s,f,[const32 mark,const32 base,const32 pointer]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append,List.append_nil] using
      reduce_context (Reduce.getLocal saved) [const32 mark,const32 base] [] (by simp [constList,isConst,const32])
  exact .tail (.tail (.tail .refl h1) h2) h3

/-- Compositional helper: an actual recursive call path must be supplied by induction.
This theorem adds only the original local argument reads and result assignment. -/
theorem recursive_copy_call_result (b : HostBindings) (s s' : StoreRecord) (f : Frame)
    (w w' : HostWorld) (acts : List BrowserAction) (j : Nat) (mark base pointer result : I32)
    (marker : f.locs[0]? = some (.int32 mark)) (limit : f.locs[1]? = some (.int32 base))
    (saved : f.locs[j]? = some (.int32 pointer)) (locals : j < f.locs.length)
    (call : BrowserRun b acts ⟨s,f,[const32 mark,const32 base,const32 pointer,.basic (.call 15)],w⟩
      ⟨s',f,[const32 result],w'⟩) :
    ∃ allActs, BrowserRun b allActs ⟨s,f,recursiveCopyCall j,w⟩
      ⟨s',setLocalFrame f j (.int32 result),[],w'⟩ := by
  have args := reduceTrans_append (recursive_copy_arguments s f j mark base pointer marker limit saved)
    [.basic (.call 15),.basic (.setLocal j)]
  obtain ⟨argActs,argRun,_⟩ := browser_run_of_reduceTrans args b w
  have args' : BrowserRun b argActs ⟨s,f,recursiveCopyCall j,w⟩
      ⟨s,f,[const32 mark,const32 base,const32 pointer,.basic (.call 15),.basic (.setLocal j)],w⟩ := by
    simpa only [recursiveCopyCall,List.cons_append,List.nil_append] using argRun
  have callRest := browser_run_append call [.basic (.setLocal j)]
  have callRest' : BrowserRun b acts
      ⟨s,f,[const32 mark,const32 base,const32 pointer,.basic (.call 15),.basic (.setLocal j)],w⟩
      ⟨s',f,[const32 result,.basic (.setLocal j)],w'⟩ := by
    simpa only [appendBrowserConfig,List.cons_append,List.nil_append] using callRest
  have assign : ReduceTuple (s',f,[const32 result,.basic (.setLocal j)])
      (s',setLocalFrame f j (.int32 result),[]) := Reduce.setLocal rfl locals rfl
  exact ⟨_,BrowserRun.tail (browser_run_trans args' callRest') (.internal assign)⟩

/-- Two separately-proved actual recursive calls compose in original car-first order.
Both call-path premises remain induction duties, not interpreter correctness assumptions. -/
theorem copy_recursive_calls_compose (b : HostBindings) (s s1 s2 : StoreRecord) (f : Frame)
    (w w1 w2 : HostWorld) (carActs cdrActs : List BrowserAction) (mark base p q rp rq : I32)
    (marker : f.locs[0]? = some (.int32 mark)) (limit : f.locs[1]? = some (.int32 base))
    (head : f.locs[5]? = some (.int32 p)) (tail : f.locs[6]? = some (.int32 q))
    (locals : 6 < f.locs.length)
    (carCall : BrowserRun b carActs ⟨s,f,[const32 mark,const32 base,const32 p,.basic (.call 15)],w⟩
      ⟨s1,f,[const32 rp],w1⟩)
    (cdrCall : BrowserRun b cdrActs
      ⟨s1,setLocalFrame f 5 (.int32 rp),[const32 mark,const32 base,const32 q,.basic (.call 15)],w1⟩
      ⟨s2,setLocalFrame f 5 (.int32 rp),[const32 rq],w2⟩) :
    ∃ acts, BrowserRun b acts ⟨s,f,copyRecursiveCalls,w⟩
      ⟨s2,setLocalFrame (setLocalFrame f 5 (.int32 rp)) 6 (.int32 rq),[],w2⟩ := by
  let f1 := setLocalFrame f 5 (.int32 rp)
  obtain ⟨leftActs,left⟩ := recursive_copy_call_result b s s1 f w w1 carActs 5 mark base p rp
    marker limit head (by omega) carCall
  have marker1 : f1.locs[0]? = some (.int32 mark) := by
    simpa only [f1,setLocalFrame_other _ 5 0 _ (by decide)] using marker
  have limit1 : f1.locs[1]? = some (.int32 base) := by
    simpa only [f1,setLocalFrame_other _ 5 1 _ (by decide)] using limit
  have tail1 : f1.locs[6]? = some (.int32 q) := by
    simpa only [f1,setLocalFrame_other _ 5 6 _ (by decide)] using tail
  have localCount : 6 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  obtain ⟨rightActs,right⟩ := recursive_copy_call_result b s1 s2 f1 w1 w2 cdrActs 6 mark base q rq
    marker1 limit1 tail1 localCount cdrCall
  have leftRest := browser_run_append left (recursiveCopyCall 6)
  have leftRest' : BrowserRun b leftActs ⟨s,f,copyRecursiveCalls,w⟩
      ⟨s1,f1,recursiveCopyCall 6,w1⟩ := by
    rw [copy_recursive_calls_exact.1]
    simpa only [appendBrowserConfig,List.nil_append] using leftRest
  exact ⟨_,browser_run_trans leftRest' right⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_recursive_calls_exact
#print axioms SectorLisp.WasmBridge.recursive_copy_arguments
#print axioms SectorLisp.WasmBridge.recursive_copy_call_result
#print axioms SectorLisp.WasmBridge.copy_recursive_calls_compose
