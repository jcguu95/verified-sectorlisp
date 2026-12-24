import SectorLispWasm.InternNewTail

namespace SectorLisp.WasmBridge
open Wasm

def internNewValues : Wasm.Expr := [.getGlobal 2,.setLocal 2,.getLocal 2,.getLocal 0,.binop .i32 (.i .add),
  .const (.int32 1),.binop .i32 (.i .add),.setLocal 3]
def internCreationFrame (f : Frame) (offset length : Nat) : Frame :=
  setLocalFrame (setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))) 3
    (.int32 (BitVec.ofNat 32 (offset+length+1)))

/-- The real frontier read and both local assignments compute the represented new end. -/
theorem intern_new_values (s : StoreRecord) (f : Frame) (offset length : Nat) (frontier : Global)
    (saved : f.locs[0]? = some (.int32 (BitVec.ofNat 32 length))) (locals : 3 < f.locs.length)
    (binding : f.inst.globs[2]? = some 2) (found : s.globals[2]? = some frontier)
    (value : frontier.val = .int32 (BitVec.ofNat 32 offset)) :
    ReduceTrans (s,f,toEList internNewValues) (s,internCreationFrame f offset length,[]) := by
  let ready := setLocalFrame f 2 (.int32 (BitVec.ofNat 32 offset))
  let rest := toEList [.getLocal 2,.getLocal 0,.binop .i32 (.i .add),.const (.int32 1),
    .binop .i32 (.i .add),.setLocal 3]
  have read : ReduceTuple (s,f,toEList internNewValues)
      (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.setLocal 2)] ++ rest) := by
    change Reduce s f ([.basic (.getGlobal 2)] ++ ([.basic (.setLocal 2)] ++ rest))
      s f ([.basic (.const (.int32 (BitVec.ofNat 32 offset)))] ++ ([.basic (.setLocal 2)] ++ rest))
    rw [← value]
    exact reduce_append (global_read_step s f 2 2 frontier binding found) ([.basic (.setLocal 2)] ++ rest)
  have put : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 offset),.basic (.setLocal 2)] ++ rest) (s,ready,rest) :=
    by
      simpa only [ReduceTuple,const32,List.nil_append] using
        reduce_append (Reduce.setLocal (s := s) (f := f) (i := 2)
          (v := .int32 (BitVec.ofNat 32 offset)) (f' := ready) rfl (by omega) rfl) rest
  have savedOffset : ready.locs[2]? = some (.int32 (BitVec.ofNat 32 offset)) := by
    simpa only [ready,setLocalFrame] using List.getElem?_set_self (by omega : 2 < f.locs.length)
  have savedLength : ready.locs[0]? = some (.int32 (BitVec.ofNat 32 length)) := by
    simpa only [ready,setLocalFrame_other _ 2 0 _ (by decide)] using saved
  let suffix : List AdministrativeInstruction := [const32 1,.basic (.binop .i32 (.i .add)),.basic (.setLocal 3)]
  have addition := reduceTrans_append (eq_token_address s ready 2 0 (BitVec.ofNat 32 offset)
    (BitVec.ofNat 32 length) savedOffset savedLength) suffix
  have next : ReduceTuple (s,ready,[const32 (BitVec.ofNat 32 offset+BitVec.ofNat 32 length)] ++ suffix)
      (s,ready,[const32 (BitVec.ofNat 32 (offset+length+1)),.basic (.setLocal 3)]) := by
    have word : BitVec.ofNat 32 offset+BitVec.ofNat 32 length+1=BitVec.ofNat 32 (offset+length+1) := by
      change BitVec.ofNat 32 offset+BitVec.ofNat 32 length+BitVec.ofNat 32 1 = _
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add]
    simpa only [ReduceTuple,suffix,List.cons_append,List.nil_append,word] using
      reduce_append (add_step s ready (BitVec.ofNat 32 offset+BitVec.ofNat 32 length) 1) [.basic (.setLocal 3)]
  have assign : ReduceTuple (s,ready,[const32 (BitVec.ofNat 32 (offset+length+1)),.basic (.setLocal 3)])
      (s,internCreationFrame f offset length,[]) :=
    Reduce.setLocal rfl (by simpa [ready,setLocalFrame] using locals) rfl
  have finish : ReduceTrans (s,ready,rest) (s,internCreationFrame f offset length,[]) := by
    simpa only [ReduceTrans,ReduceTuple,rest,suffix,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32]
      using (addition.tail next).tail assign
  have prefixRun : ReduceTrans (s,f,toEList internNewValues) (s,ready,rest) :=
    .tail (.tail .refl read) put
  exact prefixRun.trans finish

/-- Actual hit33, then real creation values, under the original native function label. -/
theorem intern_new_entry (b : HostBindings) (s : StoreRecord) (caller f : Frame) (w : HostWorld)
    (offset length : Nat) (frontier : Global) (hitAddress : Nat)
    (saved : f.locs[0]? = some (.int32 (BitVec.ofNat 32 length))) (locals : 3 < f.locs.length)
    (binding : f.inst.globs[2]? = some 2) (found : s.globals[2]? = some frontier)
    (value : frontier.val = .int32 (BitVec.ofNat 32 offset))
    (hitBinding : f.inst.funcs[3]? = some hitAddress)
    (hitClosure : s.funcs[hitAddress]? = some (.funcHost (.tf [.i32] []) (.hostfuncidx 3))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 f [.label 1 [] (toEList internNewSuffix)]],w⟩
      ⟨s,caller,[.local 1 (internCreationFrame f offset length) [.label 1 []
        (toEList (InternBody.capacity ++ InternBody.copyEntry ++ InternBody.copyLoop ++ InternBody.finish))]],hitWorld w 33⟩ := by
  let rest := toEList (InternBody.capacity ++ InternBody.copyEntry ++ InternBody.copyLoop ++ InternBody.finish)
  obtain ⟨hitActions,hit⟩ := browser_hit_call b s f w hitAddress 33 hitBinding hitClosure
  have values := intern_new_values s f offset length frontier saved locals binding found value
  obtain ⟨valueActions,valueRun,_⟩ := browser_run_of_reduceTrans values b (hitWorld w 33)
  have run := browser_run_trans (browser_run_append hit (toEList internNewValues ++ rest))
    (browser_run_append valueRun rest)
  have wrapped := browser_run_native (browser_run_label run 1 []) caller 1
  refine ⟨hitActions ++ valueActions,?_⟩
  simpa only [internNewSuffix,InternBody.newEntry,internNewValues,toEList,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,rest,const32,
    nativeBrowserConfig,labelBrowserConfig,appendBrowserConfig] using wrapped

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.intern_new_values
#print axioms SectorLisp.WasmBridge.intern_new_entry
