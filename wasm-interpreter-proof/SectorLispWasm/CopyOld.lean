import SectorLispWasm.CopyIndex

namespace SectorLisp.WasmBridge
open Wasm

/-- The original hit(23) call returns before the saved pointer and explicit return instruction. -/
theorem copy_old_branch (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld) (p : I32)
    (address : Nat) (saved : f.locs[2]? = some (.int32 p))
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts ⟨s,f,toEList CopyBody.oldBranch,w⟩
      ⟨s,f,[const32 p,.basic .return_],{w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := by
  obtain ⟨acts,hit⟩ := browser_hit_call b s f w address 23 binding closure
  have hit' := browser_run_append hit [.basic (.getLocal 2),.basic .return_]
  have read : ReduceTuple (s,f,[.basic (.getLocal 2),.basic .return_])
      (s,f,[const32 p,.basic .return_]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) [.basic .return_]
  refine ⟨acts ++ [.internal],?_⟩
  simpa only [appendBrowserConfig,CopyBody.oldBranch,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,const32] using BrowserRun.tail hit' (.internal read)

/-- The old-pointer path after index calculation, including hit and early return through actual native labels. -/
theorem copy_old_after_index (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (p idx mark : I32) (address : Nat) (rest : List AdministrativeInstruction)
    (saved : f.locs[2]? = some (.int32 p))
    (index : f.locs[3]? = some (.int32 idx)) (marker : f.locs[0]? = some (.int32 mark))
    (old : idx.toNat < mark.toNat)
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList CopyBody.oldCheck ++ rest)]],w⟩
      ⟨s,caller,[const32 p],{w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := by
  have check := reduceTrans_append (copy_old_check s f idx mark index marker old) rest
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans check b w
  have prepare := browser_run_native (browser_run_label pre 1 []) caller 1
  have prepare' : BrowserRun b preActs
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList CopyBody.oldCheck ++ rest)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) CopyBody.oldBranch)] ++ rest)]],w⟩ := prepare
  have enter : Reduce s f [.basic (.block (.result none) CopyBody.oldBranch)]
      s f [.label 0 [] (toEList CopyBody.oldBranch)] :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have enterWrapped : Reduce s caller
      [.local 1 f [.label 1 [] ([.basic (.block (.result none) CopyBody.oldBranch)] ++ rest)]]
      s caller [.local 1 f [.label 1 [] ([.label 0 [] (toEList CopyBody.oldBranch)] ++ rest)]] :=
    Reduce.local (reduce_label_context (reduce_append enter rest) 1)
  obtain ⟨bodyActs,body⟩ := copy_old_branch b s f w p address saved binding closure
  have bodyWrapped := browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have bodyWrapped' : BrowserRun b bodyActs
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList CopyBody.oldBranch)] ++ rest)]],w⟩
      ⟨s,caller,[.local 1 f [.label 1 [] ([.label 0 [] [const32 p,.basic .return_]] ++ rest)]],
        {w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := bodyWrapped
  have prepared := BrowserRun.tail prepare' (.internal enterWrapped)
  have path := BrowserRun.tail (browser_run_trans prepared bodyWrapped')
    (.internal (copy_atom_return s caller f p rest))
  exact ⟨_,path⟩


/-- Entire old-pointer path after tick, including actual false atom check, index assignment and early return. -/
theorem copy_old_after_tick (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (p mark : I32) (address : Nat) (rest : List AdministrativeInstruction)
    (saved : f.locs[2]? = some (.int32 p)) (marker : f.locs[0]? = some (.int32 mark))
    (locals : 3 < f.locs.length) (cell : 32768 ≤ p.toNat)
    (old : (copyIndex p).toNat < mark.toNat)
    (binding : f.inst.funcs[3]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 []
        (toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)]],w⟩
      ⟨s,caller,[const32 p],{w with rules := if (23 : I32) ∈ w.rules then w.rules else 23::w.rules}⟩ := by
  let f1 := setLocalFrame f 3 (.int32 (copyIndex p))
  have skip := reduceTrans_append (copy_atom_false s f p saved cell)
    (toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)
  have indexed := reduceTrans_append (copy_index_execution s f p saved locals)
    (toEList CopyBody.oldCheck ++ rest)
  have skip' : ReduceTrans
      (s,f,toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)
      (s,f,toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest) := by
    simpa only [List.append_assoc,List.nil_append] using skip
  have indexed' : ReduceTrans (s,f,toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ rest)
      (s,f1,toEList CopyBody.oldCheck ++ rest) := by
    simpa only [List.append_assoc,List.nil_append] using indexed
  have prepared := reduceTrans_native_context (skip'.trans indexed') caller 1
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans prepared b w
  have saved1 : f1.locs[2]? = some (.int32 p) := by
    simpa only [f1,setLocalFrame_other _ 3 2 _ (by decide)] using saved
  have marker1 : f1.locs[0]? = some (.int32 mark) := by
    simpa only [f1,setLocalFrame_other _ 3 0 _ (by decide)] using marker
  have index1 : f1.locs[3]? = some (.int32 (copyIndex p)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self locals
  obtain ⟨oldActs,path⟩ := copy_old_after_index b s caller f1 w p (copyIndex p) mark address rest
    saved1 index1 marker1 old binding closure
  exact ⟨_,browser_run_trans pre path⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_old_branch
#print axioms SectorLisp.WasmBridge.copy_old_after_index
#print axioms SectorLisp.WasmBridge.copy_old_after_tick
