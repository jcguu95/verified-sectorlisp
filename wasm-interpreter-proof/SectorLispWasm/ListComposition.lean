import SectorLispWasm.ListProperRefinement

namespace SectorLisp.WasmBridge
open Wasm

/-- Compose the actual head instructions with a supplied child execution.
The eventual mutual source induction must provide that child execution. -/
theorem list_head_composition (env : PutRuntime) (b : HostBindings) (s s' : StoreRecord) (f : Frame)
    (head : I32) (registers middle : AssemblyPrinter.PrintRegisters) (marker : X86.Byte) (w w' : HostWorld)
    (childActs : List BrowserAction) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (savedHead : f.locs[3]? = some (.int32 head))
    (savedRegisters : f.locs[2]? = some (.int32 (registerWord registers)))
    (savedMarker : f.locs[1]? = some (.int32 (extendedByte marker))) (locals : 5 < f.locs.length)
    (noMutations : w.mutations = [])
    (outRoom : w.output.length+(characterBytes (extendedByte marker)).length ≤ 262144)
    (eventRoom : w.events.length+(characterBytes (extendedByte marker)).length ≤ 524288)
    (child : BrowserRun b childActs
      ⟨s,f,[const32 head,const32 (registerWord (AssemblyPrinter.putCharacter registers marker)),.basic (.call 34)],
        characterWorld w (extendedByte marker)⟩
      ⟨s',f,[const32 (registerWord middle)],w'⟩) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList listHead,w⟩
      ⟨s',setLocalFrame f 5 (.int32 (registerWord middle)),[],w'⟩ := by
  obtain ⟨argActs,args,_⟩ := browser_run_of_reduceTrans
    (list_head_arguments s f head (registerWord registers) (extendedByte marker)
      savedHead savedRegisters savedMarker) b w
  obtain ⟨putActs,put⟩ := put_correct env b s f w (registerWord registers) (extendedByte marker)
    instEq funcs noMutations outRoom eventRoom
  rw [put_registers_refine] at put
  have expanded := browser_run_append (browser_run_values put [.int32 head])
    [.basic (.call 34),.basic (.setLocal 5)]
  have expanded' : BrowserRun b putActs
      ⟨s,f,[const32 head,const32 (registerWord registers),const32 (extendedByte marker),
        .basic (.call 32),.basic (.call 34),.basic (.setLocal 5)],w⟩
      ⟨s,f,[const32 head,const32 (registerWord (AssemblyPrinter.putCharacter registers marker)),
        .basic (.call 34),.basic (.setLocal 5)],characterWorld w (extendedByte marker)⟩ := by
    simpa only [valuesBrowserConfig,appendBrowserConfig,vToEList,const32,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using expanded
  have path := browser_run_trans (browser_run_trans args expanded') (browser_run_append child [.basic (.setLocal 5)])
  have save : ReduceTuple (s',f,[const32 (registerWord middle),.basic (.setLocal 5)])
      (s',setLocalFrame f 5 (.int32 (registerWord middle)),[]) := Reduce.setLocal rfl locals rfl
  exact ⟨_,BrowserRun.tail path (.internal save)⟩

/-- Real hit36 and tail/space/register reads followed by a supplied recursive list35 run.
This helper retains the child premise; it is not the complete recursive correctness theorem. -/
theorem list_cons_branch (env : OutputRuntime) (b : HostBindings) (s s' : StoreRecord) (f : Frame)
    (tail : I32) (middle out : AssemblyPrinter.PrintRegisters) (w w' : HostWorld)
    (childActs : List BrowserAction) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (savedTail : f.locs[4]? = some (.int32 tail))
    (savedMiddle : f.locs[5]? = some (.int32 (registerWord middle)))
    (child : BrowserRun b childActs
      ⟨s,f,[const32 tail,const32 32,const32 (registerWord middle),.basic (.call 35)],hitWorld w 36⟩
      ⟨s',f,[const32 (registerWord out)],w'⟩) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList listConsBranch,w⟩
      ⟨s',f,[const32 (registerWord out),.basic .return_],w'⟩ := by
  obtain ⟨hitActs,hit⟩ := browser_hit_call b s f w env.hitAddress 36
    (by rw [instEq]; exact env.hitBinding) (by rw [funcs]; exact env.hitClosure)
  have hitRest := browser_run_append hit (toEList [.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_])
  obtain ⟨argActs,args,_⟩ := browser_run_of_reduceTrans
    (list_cons_arguments s f tail (registerWord middle) savedTail savedMiddle) b (hitWorld w 36)
  have path := browser_run_trans (browser_run_trans hitRest args) (browser_run_append child [.basic .return_])
  refine ⟨hitActs ++ argActs ++ childActs,?_⟩
  simpa only [appendBrowserConfig,listConsBranch,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,const32] using path

/-- Real cell-tail selection, recursive branch context and early return through native labels. -/
theorem list_cons_suffix (env : OutputRuntime) (b : HostBindings) (s s' : StoreRecord) (caller f : Frame)
    (tail : I32) (middle out : AssemblyPrinter.PrintRegisters) (w w' : HostWorld)
    (childActs : List BrowserAction) (instEq : f.inst = env.inst) (funcs : s.funcs = env.funcs)
    (savedTail : f.locs[4]? = some (.int32 tail)) (cell : 32768 ≤ tail.toNat)
    (savedMiddle : f.locs[5]? = some (.int32 (registerWord middle)))
    (child : BrowserRun b childActs
      ⟨s,f,[const32 tail,const32 32,const32 (registerWord middle),.basic (.call 35)],hitWorld w 36⟩
      ⟨s',f,[const32 (registerWord out)],w'⟩) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList (listConsCheck ++ listNilCheck ++ listDotted))]],w⟩
      ⟨s',caller,[const32 (registerWord out)],w'⟩ := by
  let rest := toEList (listNilCheck ++ listDotted)
  have selected := reduceTrans_append (list_cons_check s f tail savedTail cell) rest
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (reduceTrans_native_context selected caller 1) b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) listConsBranch)] ++ rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList listConsBranch)] ++ rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl) rest) 1)
  obtain ⟨bodyActs,body⟩ := list_cons_branch env b s s' f tail middle out w w' childActs instEq funcs
    savedTail savedMiddle child
  have wrapped := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have wrapped' : BrowserRun b bodyActs
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList listConsBranch)] ++ rest)]],w⟩
      ⟨s',caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 (registerWord out),.basic .return_]] ++ rest)]],w'⟩ := wrapped
  have path := BrowserRun.tail (browser_run_trans (BrowserRun.tail pre (.internal enter)) wrapped')
    (.internal (copy_atom_return s' caller f (registerWord out) rest))
  refine ⟨((preActs ++ [.internal]) ++ bodyActs) ++ [.internal],?_⟩
  simpa only [toEList,List.map_append,List.append_assoc,rest] using path

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.list_head_composition
#print axioms SectorLisp.WasmBridge.list_cons_branch
#print axioms SectorLisp.WasmBridge.list_cons_suffix
