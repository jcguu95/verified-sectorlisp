import SectorLispWasm.CopyPrefix

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copyReadyFrame (f : Frame) (index : Nat) (p q : Ptr) : Frame :=
  copyFieldsFrame (setLocalFrame (setLocalFrame f 3 (.int32 (BitVec.ofNat 32 index)))
    4 (.int32 (BitVec.ofNat 32 (cellAddress index)))) p q

def copyPostTick : List AdministrativeInstruction :=
  toEList CopyBody.atomCheck ++ toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++
    toEList (CopyBody.recurseCode.take 20) ++ toEList (CopyBody.recurseCode.drop 20)

theorem copy_post_tick_exact : toEList CopyBody.body = [.basic (.call 6)] ++ copyPostTick := by decide +kernel

/-- From the real post-tick function frame to the first recursive call, with source fields loaded. -/
theorem copy_recursive_after_tick (b : HostBindings) (s : StoreRecord) (caller f : Frame)
    (w : HostWorld) (m : Memory) (heap : Heap) (next index : Nat) (mark base : I32) (p q : Ptr)
    (hitAddress requireAddress : Nat) (encoded : 32768+4*index < 4294967296)
    (saved : f.locs[2]? = some (.int32 (runtimeWord (.cell index))))
    (marker : f.locs[0]? = some (.int32 mark)) (limit : f.locs[1]? = some (.int32 base))
    (new : mark.toNat ≤ index) (room : index < base.toNat) (locals : 6 < f.locs.length)
    (hitBinding : f.inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)))
    (requireBinding : f.inst.funcs[5]? = some requireAddress)
    (requireClosure : s.funcs[requireAddress]? = some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (stored : HeapStored heap next (memoryView m.data)) (allocated : index < next)
    (found : heap index = some (p,q)) (fits : cellAddress index < 4294967296)
    (capacity : cellAddress index+8 ≤ lengthMem m) :
    ∃ acts, BrowserRun b acts
      ⟨s,caller,[.local 1 f [.label 1 [] copyPostTick]],w⟩
      ⟨s,caller,[.local 1 (copyReadyFrame f index p q)
        [.label 1 [] (toEList (CopyBody.recurseCode.drop 20))]],
        {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
  let f1 := setLocalFrame f 3 (.int32 (BitVec.ofNat 32 index))
  let residual := toEList (CopyBody.recurseCode.take 20) ++ toEList (CopyBody.recurseCode.drop 20)
  have indexFits : index < 4294967296 := by omega
  have word : copyIndex (runtimeWord (.cell index)) = BitVec.ofNat 32 index := by
    apply BitVec.eq_of_toNat_eq
    rw [copy_index_source index encoded]
    exact (Nat.mod_eq_of_lt indexFits).symm
  have skip := reduceTrans_append (copy_atom_false s f (runtimeWord (.cell index)) saved
    (copy_cell_tag index encoded)) (toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ residual)
  have skip' : ReduceTrans (s,f,copyPostTick)
      (s,f,toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ residual) := by
    simpa only [copyPostTick,residual,List.append_assoc,List.nil_append] using skip
  have indexed := reduceTrans_append (copy_index_execution s f (runtimeWord (.cell index)) saved (by omega))
    (toEList CopyBody.oldCheck ++ residual)
  have indexed' : ReduceTrans (s,f,toEList CopyBody.indexCode ++ toEList CopyBody.oldCheck ++ residual)
      (s,f1,toEList CopyBody.oldCheck ++ residual) := by
    simpa only [word,List.append_assoc,List.nil_append] using indexed
  have savedIndex : f1.locs[3]? = some (.int32 (BitVec.ofNat 32 index)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self (by omega : 3 < f.locs.length)
  have marker1 : f1.locs[0]? = some (.int32 mark) := by
    simpa only [f1,setLocalFrame_other _ 3 0 _ (by decide)] using marker
  have limit1 : f1.locs[1]? = some (.int32 base) := by
    simpa only [f1,setLocalFrame_other _ 3 1 _ (by decide)] using limit
  have localCount : 6 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have newWord : mark.toNat ≤ (BitVec.ofNat 32 index).toNat := by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt indexFits] using new
  have oldFalse := reduceTrans_append (copy_old_false s f1 (BitVec.ofNat 32 index) mark savedIndex marker1 newWord) residual
  have oldFalse' : ReduceTrans (s,f1,toEList CopyBody.oldCheck ++ residual) (s,f1,residual) := by
    simpa only [List.nil_append] using oldFalse
  have pre := reduceTrans_native_context ((skip'.trans indexed').trans oldFalse') caller 1
  obtain ⟨preActs,preRun,_⟩ := browser_run_of_reduceTrans pre b w
  obtain ⟨fieldActs,fields⟩ := copy_recursive_entry b s f1 w m heap next index base p q
    hitAddress requireAddress indexFits savedIndex limit1 room localCount hitBinding hitClosure
    requireBinding requireClosure binding memory stored allocated found fits capacity
  have fieldRest := browser_run_append fields (toEList (CopyBody.recurseCode.drop 20))
  have nested := browser_run_native (browser_run_label fieldRest 1 []) caller 1
  have nested' : BrowserRun b fieldActs
      ⟨s,caller,[.local 1 f1 [.label 1 [] residual]],w⟩
      ⟨s,caller,[.local 1 (copyReadyFrame f index p q)
        [.label 1 [] (toEList (CopyBody.recurseCode.drop 20))]],
        {w with rules := if (24 : I32) ∈ w.rules then w.rules else 24::w.rules}⟩ := by
    simpa only [appendBrowserConfig,nativeBrowserConfig,labelBrowserConfig,residual,copyReadyFrame,f1,List.nil_append] using nested
  exact ⟨_,browser_run_trans preRun nested'⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_post_tick_exact
#print axioms SectorLisp.WasmBridge.copy_recursive_after_tick
