import SectorLispWasm.Calls

namespace SectorLisp.WasmBridge
open Wasm

/-- Real label context used by a void-result block. -/
theorem reduce_label_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (h : Reduce s f es s' f' es') (n : Nat) :
    Reduce s f [.label n [] es] s' f' [.label n [] es'] :=
  Reduce.label es es' 1 (.rec_ [] n [] (.base [] []) []) h
    (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])

theorem reduceTrans_label_context {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (h : ReduceTrans (s,f,es) (s',f',es')) (n : Nat) :
    ReduceTrans (s,f,[.label n [] es]) (s',f',[.label n [] es']) := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction},
      ReduceTrans u v → ReduceTrans (u.1,u.2.1,[.label n [] u.2.2])
        (v.1,v.2.1,[.label n [] v.2.2]) := by
    intro u v hv
    induction hv with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      rcases b with ⟨sb,fb,eb⟩
      rcases c with ⟨sc,fc,ec⟩
      exact .tail ih (reduce_label_context hbc n)
  exact lift h

/-- Open a real void block, execute its body, and close its label normally. -/
theorem void_block_execution {s s' : StoreRecord} {f f' : Frame} {body : Wasm.Expr}
    (exec : ReduceTrans (s,f,toEList body) (s',f',[])) :
    ReduceTrans (s,f,[.basic (.block (.result none) body)]) (s',f',[]) := by
  have enter : ReduceTuple (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have first : ReduceTrans (s,f,[.basic (.block (.result none) body)])
      (s,f,[.label 0 [] (toEList body)]) := .tail .refl enter
  have leave : ReduceTuple (s',f',[.label 0 [] []]) (s',f',[]) := .simple (.labelConst rfl)
  exact ((first.trans (reduceTrans_label_context exec 0)).tail leave)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.reduce_label_context
#print axioms SectorLisp.WasmBridge.reduceTrans_label_context
#print axioms SectorLisp.WasmBridge.void_block_execution
