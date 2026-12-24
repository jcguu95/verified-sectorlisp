import SectorLispWasm.ListComposition

namespace SectorLisp.WasmBridge
open Wasm

/-- Actual unsigned object tag check exits the empty branch for a cell. -/
theorem object_cell_check (s : StoreRecord) (f : Frame) (p : I32)
    (saved : f.locs[0]? = some (.int32 p)) (cell : 32768 ≤ p.toNat) :
    ReduceTrans (s,f,toEList objectCheck) (s,f,[]) := by
  have cmp : appRelop (.i (.lt .u)) (.int32 p) (.int32 (BitVec.ofNat 32 32768)) = false := by
    change decide (p.toNat < 32768) = false
    simp only [show ¬p.toNat<32768 by omega,decide_false]
  have selected : ReduceTrans (s,f,toEList objectCheck) (s,f,[.basic (.block (.result none) [])]) := by
    simpa only [objectCheck,BitVec.ofNat_eq_ofNat,cmp,Bool.false_eq_true,ite_false] using
      local_unsigned_if s f 0 p (BitVec.ofNat 32 32768) (.lt .u) objectAtomBranch [] saved
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

theorem object_list_arguments (s : StoreRecord) (f : Frame) (p registers : I32)
    (savedP : f.locs[0]? = some (.int32 p)) (savedRegisters : f.locs[1]? = some (.int32 registers)) :
    ReduceTrans (s,f,toEList objectListArgs)
      (s,f,[const32 p,const32 40,const32 registers,.basic (.call 35)]) := by
  have first : ReduceTuple (s,f,toEList objectListArgs)
      (s,f,[const32 p,const32 40,.basic (.getLocal 1),.basic (.call 35)]) :=
    reduce_append (Reduce.getLocal savedP) [const32 40,.basic (.getLocal 1),.basic (.call 35)]
  have second : ReduceTuple (s,f,[const32 p,const32 40,.basic (.getLocal 1),.basic (.call 35)])
      (s,f,[const32 p,const32 40,const32 registers,.basic (.call 35)]) :=
    reduce_context (Reduce.getLocal savedRegisters) [const32 p,const32 40] [.basic (.call 35)] rfl
  exact .tail (.tail .refl first) second

/-- Full native object34 cell path, composed with a supplied list35 execution.
The mutual source induction must discharge this explicit child premise. -/
theorem object_cell_composition (env : ObjectRuntime) (b : HostBindings) (s s' : StoreRecord) (caller : Frame)
    (m : Memory) (fuel : Nat) (steps p registers out : I32) (w w' : HostWorld)
    (childActs : List BrowserAction) (state : PrintRuntimeState env.toPrintRuntime fuel steps s m)
    (instEq : caller.inst = env.inst) (positive : 0 < fuel) (cell : 32768 ≤ p.toNat)
    (child : BrowserRun b childActs
      ⟨printTickStore env.toPrintRuntime s fuel steps,{inst := env.inst,locs := [.int32 p,.int32 registers]},
        [const32 p,const32 40,const32 registers,.basic (.call 35)],w⟩
      ⟨s',{inst := env.inst,locs := [.int32 p,.int32 registers]},[const32 out],w'⟩) :
    ∃ acts, BrowserRun b acts ⟨s,caller,[const32 p,const32 registers,.basic (.call 34)],w⟩
      ⟨s',caller,[const32 out],w'⟩ := by
  let entry : Frame := {inst := env.inst,locs := [.int32 p,.int32 registers]}
  let s1 := printTickStore env.toPrintRuntime s fuel steps
  have savedP : entry.locs[0]? = some (.int32 p) := by simp [entry]
  have savedRegisters : entry.locs[1]? = some (.int32 registers) := by simp [entry]
  have call : ReduceTuple (s,caller,[const32 p,const32 registers,.basic (.call 34)])
      (s,caller,[const32 p,const32 registers,.invoke env.objectAddress]) :=
    reduce_context (Reduce.call (by rw [instEq]; exact env.objectBinding)) [const32 p,const32 registers] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 p,const32 registers,.invoke env.objectAddress])
      (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]) :=
    Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [] PrintBody.object)
      [.i32,.i32] [] [.int32 p,.int32 registers] 2 0 [] env.inst
      (by rw [state.funcs]; exact env.objectClosure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨tick,_⟩ := state.tickExecution positive entry rfl
  have check := object_cell_check s1 entry p savedP cell
  have args := object_list_arguments s1 entry p registers savedP savedRegisters
  have tickRest := reduceTrans_append tick (toEList (objectCheck ++ objectListArgs))
  have checkRest := reduceTrans_append check (toEList objectListArgs)
  have path : ReduceTrans (s,entry,toEList PrintBody.object)
      (s1,entry,[const32 p,const32 40,const32 registers,.basic (.call 35)]) := by
    simpa only [ReduceTrans,ReduceTuple,object_body_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.nil_append,s1] using (tickRest.trans checkRest).trans args
  have entered := (.tail (.tail .refl call) invoke : ReduceTrans
    (s,caller,[const32 p,const32 registers,.basic (.call 34)])
    (s,caller,[.local 1 entry [.label 1 [] (toEList PrintBody.object)]]))
  obtain ⟨preActs,pre,_⟩ := browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context path caller 1)) b w
  have wrapped := browser_run_native (browser_run_label child 1 []) caller 1
  have finish : ReduceTuple (s',caller,[.local 1 entry [.label 1 [] [const32 out]]])
      (s',caller,[.local 1 entry [const32 out]]) := Reduce.local (.simple (.labelConst rfl))
  have returnStep : ReduceTuple (s',caller,[.local 1 entry [const32 out]]) (s',caller,[const32 out]) :=
    .simple (.localConst rfl rfl)
  exact ⟨_,BrowserRun.tail (BrowserRun.tail (browser_run_trans pre wrapped) (.internal finish)) (.internal returnStep)⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.object_cell_check
#print axioms SectorLisp.WasmBridge.object_list_arguments
#print axioms SectorLisp.WasmBridge.object_cell_composition
