import SectorLispWasm.HostContext

namespace SectorLisp.WasmBridge
open Wasm

/-- Native call wrapper for a concrete, separately-proved mixed machine/host body path.
This compositional helper never supplies an unproved body's correctness. -/
theorem browser_call_native_execution (b : HostBindings) (s s' : StoreRecord) (w w' : HostWorld)
    (caller finished : Frame) (inst : Instance) (index address : Nat)
    (params results locals : List ValueType) (body : Wasm.Expr) (args values : List Wasm.Value)
    (acts : List BrowserAction)
    (binding : caller.inst.funcs[index]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf params results) locals body))
    (arguments : args.length = params.length) (outputs : values.length = results.length)
    (run : BrowserRun b acts ⟨s,{locs := args ++ nZeros locals,inst := inst},toEList body,w⟩
      ⟨s',finished,vToEList values,w'⟩) :
    BrowserRun b ([.internal,.internal] ++ acts ++ [.internal,.internal])
      ⟨s,caller,vToEList args ++ [.basic (.call index)],w⟩ ⟨s',caller,vToEList values,w'⟩ := by
  let entry : Frame := {locs := args ++ nZeros locals,inst := inst}
  have callStep : ReduceTuple (s,caller,vToEList args ++ [.basic (.call index)])
      (s,caller,vToEList args ++ [.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call binding) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args ++ [.invoke address])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf params results) locals body)
      params locals args args.length locals.length (nZeros locals) inst
      closure rfl rfl rfl rfl arguments.symm rfl rfl rfl rfl
  have enter : BrowserRun b [.internal,.internal]
      ⟨s,caller,vToEList args ++ [.basic (.call index)],w⟩
      ⟨s,caller,[.local results.length entry [.label results.length [] (toEList body)]],w⟩ :=
    .tail (.tail (.refl _) (.internal callStep)) (.internal invoke)
  have nested := browser_run_native (browser_run_label run results.length []) caller results.length
  have nested' : BrowserRun b acts
      ⟨s,caller,[.local results.length entry [.label results.length [] (toEList body)]],w⟩
      ⟨s',caller,[.local results.length finished [.label results.length [] (vToEList values)]],w'⟩ := nested
  have labelStep : ReduceTuple
      (s',caller,[.local results.length finished [.label results.length [] (vToEList values)]])
      (s',caller,[.local results.length finished (vToEList values)]) :=
    Reduce.local (.simple (.labelConst (v_to_e_is_const_list values)))
  have returnStep : ReduceTuple (s',caller,[.local results.length finished (vToEList values)])
      (s',caller,vToEList values) :=
    .simple (.localConst (v_to_e_is_const_list values) ((v_to_e_size values).trans outputs))
  have path := BrowserRun.tail (BrowserRun.tail (browser_run_trans enter nested') (.internal labelStep))
    (.internal returnStep)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using path

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_call_native_execution
