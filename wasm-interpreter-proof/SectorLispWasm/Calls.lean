import SectorLispWasm.Execution
import Wasm.Properties

namespace SectorLisp.WasmBridge
open Wasm

/-- Lift a machine step into the label and local frame introduced by native invocation. -/
theorem reduce_native_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (h : Reduce s f es s' f' es')
    (caller : Frame) (n : Nat) :
    Reduce s caller [.local n f [.label n [] es]]
      s' caller [.local n f' [.label n [] es']] := by
  apply Reduce.local
  exact Reduce.label es es' 1 (.rec_ [] n [] (.base [] []) []) h
    (by simp [lfilled, lfill, constList]) (by simp [lfilled, lfill, constList])

/-- Finite body executions remain legal inside the actual Wasm function frame. -/
theorem reduceTrans_native_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction}
    (h : ReduceTrans (s,f,es) (s',f',es')) (caller : Frame) (n : Nat) :
    ReduceTrans (s,caller,[.local n f [.label n [] es]])
      (s',caller,[.local n f' [.label n [] es']]) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v →
      ReduceTrans (u.1,caller,[.local n u.2.1 [.label n [] u.2.2]])
        (v.1,caller,[.local n v.2.1 [.label n [] v.2.2]]) := by
    intro u v hv
    induction hv with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      rcases b with ⟨sb,fb,eb⟩
      rcases c with ⟨sc,fc,ec⟩
      exact .tail ih (reduce_native_context hbc caller n)
  exact lift h

/-- Discharge direct call, native invocation, function-frame execution and normal return.
The body execution is a compositional premise to be proved separately for each concrete function. -/
theorem call_native_execution (s s' : StoreRecord) (caller finished : Frame)
    (inst : Instance) (index address : Nat) (params results locals : List ValueType)
    (body : Wasm.Expr) (args values : List Wasm.Value)
    (lookup : caller.inst.funcs[index]? = some address)
    (closure : s.funcs[address]? = some (.funcNative inst (.tf params results) locals body))
    (arguments : args.length = params.length) (outputs : values.length = results.length)
    (exec : ReduceTrans (s, {locs := args ++ nZeros locals, inst := inst}, toEList body)
      (s',finished,vToEList values)) :
    ReduceTrans (s,caller,vToEList args ++ [.basic (.call index)])
      (s',caller,vToEList values) := by
  let entry : Frame := {locs := args ++ nZeros locals, inst := inst}
  have callStep : ReduceTuple (s,caller,vToEList args ++ [.basic (.call index)])
      (s,caller,vToEList args ++ [.invoke address]) := by
    simpa only [ReduceTuple, List.append_nil] using
      reduce_context (Reduce.call lookup) (vToEList args) [] (v_to_e_is_const_list args)
  have invokeStep : ReduceTuple (s,caller,vToEList args ++ [.invoke address])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) := by
    exact Reduce.invokeNative (.funcNative inst (.tf params results) locals body)
      params locals args args.length locals.length (nZeros locals) inst
      closure rfl rfl rfl rfl arguments.symm rfl rfl rfl rfl
  have nested := reduceTrans_native_context exec caller results.length
  have labelStep : ReduceTuple
      (s',caller,[.local results.length finished [.label results.length [] (vToEList values)]])
      (s',caller,[.local results.length finished (vToEList values)]) :=
    Reduce.local (.simple (.labelConst (v_to_e_is_const_list values)))
  have returnStep : ReduceTuple (s',caller,[.local results.length finished (vToEList values)])
      (s',caller,vToEList values) :=
    .simple (.localConst (v_to_e_is_const_list values) ((v_to_e_size values).trans outputs))
  have enter : ReduceTrans (s,caller,vToEList args ++ [.basic (.call index)])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    .tail (.tail .refl callStep) invokeStep
  exact ((enter.trans nested).tail labelStep).tail returnStep

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.reduce_native_context
#print axioms SectorLisp.WasmBridge.reduceTrans_native_context
#print axioms SectorLisp.WasmBridge.call_native_execution
